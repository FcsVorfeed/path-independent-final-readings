
"""用 Lean 4.27.0 导出声明和传递依赖，由 Rust 版 Nanoda 独立重放。
基于《分支与终局》1.4 的独立重放脚本改写。仅用 Python 标准库。
默认从 LEAN_PATH 取 Mathlib 路径。未提供独立内核时只在 Lean 端复核。
命令行指定 lean、lean4export 源码目录、nanoda_bin。
默认只写临时目录。--save 指定不存在的新目录，保留中间文件以供人工复查。
"""
import argparse, sys, os, re, json, hashlib, shutil, subprocess, tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
here=Path(__file__).resolve().parent
proof=here
allowed=['Classical.choice','Quot.sound','propext']
def ok(cond,why):
    if not cond: raise RuntimeError(why)
def sha(p):
    with Path(p).open('rb') as f:
        h=hashlib.sha256()
        for data in iter(lambda:f.read(1<<20),b''): h.update(data)
        return h.hexdigest()
def linehash(p):
    return hashlib.sha256(p.read_text('utf-8-sig').encode('utf8')).hexdigest()
def invoke(cmd,path,env,output=None,fail=False):
    with (output.open('wb') if output else nullcontext(subprocess.PIPE)) as fd:
        p=subprocess.run(list(map(str,cmd)),cwd=path,env=env,stdin=subprocess.DEVNULL,stdout=fd,stderr=subprocess.PIPE)
    log=((p.stdout or b'')+p.stderr).decode('utf8','replace')
    ok((p.returncode!=0)==fail,' '.join(map(str,cmd))[:250]+'\n'+log[-3100:])
    if not fail:ok(not re.search(r'(?i)(^|\s)(error|panic|warning):',log),log[-1800:])
    return log.strip()
def dump(obj,dest):
    dest.write_text(json.dumps(obj,ensure_ascii=False,indent=2),'utf8')
def scan(p,wanted):
    names={0:''}
    decl=set()
    axioms=[]
    count=0
    with p.open('rb') as f:
        meta=json.loads(next(f))['meta']
        ok(meta['lean']['version']=='4.27.0' and meta['format']['version']=='3.1.0',meta)
        for data in f:
            if b'"in":' in data and (b'"str":' in data or b'"num":' in data):
                ent=json.loads(data)
                if 'in' in ent:
                    part=ent.get('str',ent.get('num'))
                    pref=names[part['pre']]
                    names[ent['in']]=(pref+'.' if pref else '')+str(part.get('str',part.get('i')))
            elif b'"thm":{' in data:
                thm=json.loads(data)['thm']
                ok('value' in thm and 'type' in thm,'缺少证明或命题')
                decl.add(names[thm['name']])
            elif b'"axiom":{' in data:
                axioms.append(names[json.loads(data)['axiom']['name']])
            count+=1
    ok(set(wanted)<=decl,sorted(set(wanted)-decl))
    ok(set(axioms)<=set(allowed),axioms)
    return sorted(axioms),len(decl),count
def checkfile(root,nanoda,data,env,expect_error=False,targets=()):
    cfg=data.with_suffix('.json')
    pp=data.with_suffix('.types.txt')
    pp.write_text('','utf8')
    dump(dict(export_file_path=str(data),use_stdin=False,num_threads=3,stack_size_bytes=67108864,
              permitted_axioms=allowed,unpermitted_axiom_hard_error=True,unsafe_permit_all_axioms=False,
              nat_extension=True,string_extension=True,print_success_message=True,
              print_axioms=True,pp_output_path=str(pp),pp_declars=list(targets),unknown_pp_declar_hard_error=True,
              pp_options=dict(proofs=False,indent=2,width=112)),cfg)
    result=invoke([nanoda,cfg],root,env,fail=expect_error)
    if not expect_error:ok(re.fullmatch(r'Checked \d+ declarations with no errors',result),result)
    return result
def entries():
    out=[]; defs=[]
    for path in sorted((proof/'Lean').glob('*.lean')):
        source=path.read_text('utf-8-sig'); ns=[]
        ok(not re.search(r'\b(?:axiom|admit|sorry|native_decide|unsafe)\b',source),path)
        for lineno,line in enumerate(source.splitlines(),1):
            if line.startswith('namespace '):
                ns.append(line[10:].strip())
            if line.startswith('end '):
                ok(line[4:].strip()==ns[-1],line); ns.pop()
            hit=re.match(r'^(?:@\[\w+\]\s+)?(theorem|lemma|structure|abbrev|def|inductive)\s+(\w+)',line)
            if hit:
                kind,name=hit.groups()
                full='.'.join(ns+[name])
                if kind in ('lemma','theorem'):out.append((full,path.name,lineno))
                else:defs.append(full)
        ok(not ns,ns)
    ok(len(out)==len(set(x[0] for x in out))>0,len(out))
    ok({'Observable.Net.nearest_exact','Observable.strong_iff','Observable.sign_probe',
        'Observable.Switch.four_numbers','Observable.Lamp.counts','Observable.grouped_bound','Observable.Common.unavoidable','Observable.Common.joint_tests',
        'Observable.Readout.both_iff','Observable.Readout.eighty_wires',
        'Observable.Triangle.split','Observable.Triangle.total_weight','Observable.Cost.equal_width',
        'Observable.Access.both_directions','Observable.Seed.first_bit'}
        <=set(x[0] for x in out),'关键命题缺失')
    return out,defs

def build(root,o):
    root=Path(root).resolve()
    # 临时目录排第一，用户预先编译的 Mathlib 路径紧随其后。
    if o.extra_path:
        extra=[str(x) for x in o.extra_path]
    else:
        extra=[str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    ok(extra,'请在 Mathlib v4.27.0 的 lake env 中运行，或通过 --extra-path 传入相应搜索路径。')
    env={**os.environ,'LEAN_PATH':os.pathsep.join([str(root)]+extra)}
    base=[o.lean,'--trust=0','-DwarningAsError=true','-j2']
    version=invoke([o.lean,'--version'],root,env)
    ok('4.27.0' in version,version)
    print(version)
    rows,defs=entries()
    targets=[name for name,_,_ in rows]
    sources={f.stem:f for f in sorted((proof/'Lean').glob('*.lean'))}
    deps={}
    for name,src in sources.items():
        shutil.copyfile(src,root/src.name)
        deps[name]=set(re.findall(r'^import\s+([\w.]+)',src.read_text('utf-8-sig'),re.M)) & set(sources)
        print(sha(src),src.name)
    def compile_(mod):
        msg=invoke(base+['-o',mod+'.olean',mod+'.lean'],root,env)
        ok('sorryAx' not in msg,mod)
    compiled=set()
    with ThreadPoolExecutor(max_workers=o.jobs) as pool:
        while len(compiled)<len(sources):
            stage=sorted(m for m in deps if m not in compiled and deps[m]<=compiled)
            ok(stage,'模块依赖未就绪')
            list(pool.map(compile_,stage))
            compiled.update(stage)
            print('从源码编译',' '.join(stage),flush=True)
    imports=['import '+x for x in sources]
    checks=imports+['set_option format.width 115']+['#check '+t for t in targets]
    body=imports+['set_option format.width 115']+['#print '+t for t in defs]
    axes=imports+['#print axioms '+t for t in targets]
    for mod,lines in [('Types',checks),('Definitions',body),('Axioms',axes)]:
        (root/(mod+'.lean')).write_text('\n'.join(lines)+'\n','utf8')
        msg=invoke(base+[mod+'.lean'],root,env)
        ok('sorryAx' not in msg and 'native_decide' not in msg,mod)
        (root/(mod+'.txt')).write_text(msg+'\n','utf8')
        if mod=='Axioms':
            ok(all("'"+name+"'" in msg for name in targets),mod)
            for values in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',msg):
                ok(set(v.strip() for v in values.split(','))<=set(allowed),values)
    print('模块',len(sources),'一一导出类型与公理的命题',len(targets),'#print 定义',len(defs))
    (root/'Index.txt').write_text('\n'.join('%s:%d  %s'%(file,n,name) for name,file,n in rows)+'\n','utf8')
    for k,(proposition,err) in enumerate([
            ('example : (19 : ℝ)/36 ≤ (1/2)/3 + 2*(1/2)/3 := by norm_num','unsolved goals'),
            ('example : (241 : ℕ) ≤ 128 := by decide','decide'),
            ('example : (11 : ℝ)/16 = 3/4 := by norm_num','unsolved goals'),
            ('example : Observable.Lamp.after Observable.Lamp.allOne Observable.Lamp.allOne 5 = '
             '⟨0,120,0,180,0,241⟩ := by rw [Observable.Lamp.counts]; norm_num','unsolved goals'),
            ('example : Observable.Readout.invisible (fun (_ : Bool) (_ : Fin 1) => false) := by '
             'rw [Observable.Readout.invisible_iff]; unfold Function.Injective; simp','unsolved goals'),
            ('example : Observable.Cost.price 14 28 ≤ 39 := by rw [Observable.Cost.fourteen]; norm_num','unsolved goals'),
            ('example : Observable.Triangle.keep (fun (_ : Bool) (_ : Unit) (_ : Unit) => 1) '
             '(fun _ _ => 1/2) (fun _ => 1/2) 1 true () () = 0 := by norm_num [Observable.Triangle.keep]','unsolved goals'),
            ('example : Observable.Access.mean [1/2] (fun l => if l = [true] then 1 else 0) * '
             'Observable.Access.mean [1/2] (fun l => if l = [false] then 1 else 0) ≤ '
             'Observable.Access.mean [1/2] (fun l => (if l = [true] then 1 else 0) * '
             '(if l = [false] then 1 else 0)) := by norm_num [Observable.Access.mean]','unsolved goals')]):
        src=root/('Wrong'+str(k)+'.lean')
        src.write_text('\n'.join(imports+[proposition])+'\n','utf8')
        report=invoke(base+[src.name],root,env,fail=True)
        ok(err in report and 'unknown' not in report.lower(),report)
        (root/('Wrong'+str(k)+'.txt')).write_text(report+'\n','utf8')
    print('Lean 拒绝八处故意错误的断言，包含互换一负表与五负表的计数。')
    if not o.nanoda:
        print('只核验 Lean。独立内核未运行。')
        return
    ok(o.export_source,'独立重放需 --export-source')
    for file,expect in [('Main.lean','bd8e350903f1382b25fe767f9086dd9882000f01085f7046ea06545e7848842a'),
                         ('Export.lean','c1c154a1b5d308acb6db78f9bfe8663c7f06c2e7ea288b31ff4e70f0225af704')]:
        src=o.export_source/file
        ok(linehash(src)==expect,'请采用说明所列 lean4export 提交版本 '+file)
        print('lean4export',file,'LF SHA-256',expect)
        shutil.copyfile(src,root/file)
    compile_('Export')
    print('Nanoda',invoke([o.nanoda,'--help'],root,env).splitlines()[0],sha(o.nanoda))
    print('unpermitted_axiom_hard_error=true, unsafe_permit_all_axioms=false, nat_extension=true, string_extension=true')
    data=root/'Results.ndjson'
    invoke([o.lean,'--run','Main.lean',*sources,'--',*targets],root,env,output=data)
    print('导出字节',data.stat().st_size,'SHA-256',sha(data),flush=True)
    axioms,num,line=scan(data,targets)
    print('逐名核验目标均带证明。目标与依赖中共',num,'条 theorem，公理',axioms,flush=True)
    print(checkfile(root,o.nanoda,data,env,targets=targets),flush=True)
    # 保留命题 2 = 2，用命题 1 = 1 的证明替换其证明项。导出文件只改这个引用。
    (root/'Negative.lean').write_text('import Std\ntheorem one_eq : (1 : Nat) = 1 := rfl\ntheorem two_eq : (2 : Nat) = 2 := rfl\n','utf8')
    compile_('Negative')
    data=root/'control.ndjson'
    invoke([o.lean,'--run','Main.lean','Negative','--','one_eq','two_eq'],root,env,output=data)
    scan(data,['one_eq','two_eq'])
    print('阳性对照',checkfile(root,o.nanoda,data,env),flush=True)
    lines=data.read_text('utf8').splitlines()
    ids={x['str']['str']:x['in'] for x in map(json.loads,lines) if 'in' in x and 'str' in x and x['str']['pre']==0}
    thm={x['thm']['name']:(i,x) for i,x in enumerate(map(json.loads,lines)) if 'thm' in x}
    _,one=thm[ids['one_eq']]
    idx,two=thm[ids['two_eq']]
    ok(one['thm']['value']!=two['thm']['value'],'对照重复')
    two['thm']['value']=one['thm']['value']
    lines[idx]=json.dumps(two,ensure_ascii=False,separators=(',',':'))
    data=root/'control-mismatch.ndjson'
    data.write_text('\n'.join(lines)+'\n',encoding='utf8',newline='\n')
    scan(data,['one_eq','two_eq'])
    failure=checkfile(root,o.nanoda,data,env,True)
    ok('self.def_eq' in failure and 'tc.rs' in failure,failure)
    (root/'rejection.txt').write_text(failure+'\n','utf8')
    print('阴性对照　把 1 = 1 的证明放到 2 = 2 上，检查器拒绝。')
    print(next(l for l in failure.splitlines() if 'self.def_eq' in l))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--jobs',default=2,type=int)
    p.add_argument('--nanoda',type=Path)
    p.add_argument('--export-source',type=Path)
    p.add_argument('--extra-path',action='append',default=[],type=Path)
    p.add_argument('--save',type=Path)
    args=p.parse_args()
    for name in ('lean','nanoda','export_source'):
        if getattr(args,name):setattr(args,name,getattr(args,name).resolve(strict=True))
    args.extra_path=[e.resolve(strict=True) for e in args.extra_path]
    if args.save:
        args.save.mkdir(parents=True,exist_ok=False)
        build(args.save,args)
    else:
        with tempfile.TemporaryDirectory(prefix='coherence-independent-') as root:
            build(Path(root),args)

