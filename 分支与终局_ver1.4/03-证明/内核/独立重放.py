
"""用 Lean 4.27.0 导出声明和传递依赖，由 Rust 版 Nanoda 独立重放。
仅用 Python 标准库。命令行指定 lean、lean4export 源码目录、nanoda_bin。
默认只写临时目录。--save 指定不存在的新目录，保留中间文件以供人工复查。
"""
import argparse, sys, os, re, json, hashlib, shutil, subprocess, tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
here=Path(__file__).resolve().parent
proof=here.parent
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
def check_binding(p):
    # 核对 Timed.guided_finish_length 的末态与无后继条件内的变量。
    # 直接按 de Bruijn 下标读项，不能靠格式化器恰好选出的局部变量名。
    expr={};names={0:''}
    with p.open('rb') as f:
        for row in f:
            item=json.loads(row)
            if 'in' in item:
                a=item.get('str',item.get('num'))
                names[item['in']]=(names[a['pre']]+'.'+str(a.get('str',a.get('i')))).lstrip('.')
            if 'ie' in item:
                i=item['ie']
                for tag in ['forallE','lam','app','const','bvar']:
                    if tag in item:
                        v=item[tag]
                        if tag=='app': expr[i]=(tag,v['fn'],v['arg'])
                        if tag in ['forallE','lam']:expr[i]=(tag,names[v['name']],v['type'],v['body'])
                        if tag=='bvar':expr[i]=(tag,v)
                        if tag=='const':expr[i]=(tag,names[v['name']])
            if 'thm' in item and names[item['thm']['name']]=='Timed.guided_finish_length':
                ty=item['thm']['type']
                break
        else:raise RuntimeError('missing guided_finish_length')
    def args(i,head):
        xs=[]
        while expr[i][0]=='app':
            _,i,x=expr[i]
            xs.append(x)
        ok(expr[i]==('const',head),expr[i])
        return xs[::-1]
    variables=[]
    while expr[ty][0]=='forallE':
        _,n,domain,ty=expr[ty]
        if n=='halt':break
        variables.append(n)
    ok(n=='halt',variables)
    neg=args(domain,'Not')[-1]
    fn=expr[args(neg,'Exists')[-1]]
    ok(fn[0]=='lam',fn)
    a,b=args(fn[-1],'EdgeLift.Repair')[-2:]
    ix=len(variables)-variables.index('t')
    ok(expr[a]==('bvar',ix) and expr[b]==('bvar',0) and ix>0,(expr[a],expr[b]))
    print('Timed.guided_finish_length　停机前提中 Repair 的末两个参数为外层末态 #'+str(ix)+' 和内层存在量 #0。')
def dump_types(root,base,env,mods,targets,group):
    src=['import '+m for m in mods]+['set_option format.width 110']+['#check '+t for t in targets]
    (root/'ListTypes.lean').write_text('\n'.join(src)+'\n','utf8')
    text=invoke(base+['ListTypes.lean'],root,env)
    lines=text.splitlines()
    positions=[i for i,l in enumerate(lines) if l and l[0]!=' ' and l.split()[0] in targets]
    ok(len(positions)==len(targets),[len(positions),len(targets)])
    body=[]
    for t,i,j in zip(targets,positions,positions[1:]+[len(lines)]):
        ok(lines[i].startswith(t+' '),lines[i])
        body.append('\n'.join(lines[i:j]))
    (root/(group+'.lean-types.txt')).write_text('\n\n'.join(body)+'\n',encoding='utf8',newline='\n')
    print('另用 Lean #check 逐条导出类型',len(positions),'行目标。')
def build(root,o):
    root=Path(root).resolve()
    env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[root]+o.extra_path))}
    base=[o.lean,'--trust=0','-DwarningAsError=true','-j2']
    print(invoke([o.lean,'--version'],root,env))
    version=invoke([o.nanoda,'--help'],root,env).splitlines()[0]
    print('Nanoda',version,'executable SHA-256',sha(o.nanoda))
    print('检查器开关　unpermitted_axiom_hard_error=true　unsafe_permit_all_axioms=false　nat_extension=true　string_extension=true')
    for src in ['Main.lean','Export.lean']:
        origin=o.export_source/src
        print('lean4export',src,'LF SHA-256',linehash(origin))
        shutil.copyfile(origin,root/src)
    invoke(base+['-o','Export.olean','Export.lean'],root,env)
    sources={}
    for extra in sorted((proof/'Lean').glob('*.lean')):
        ok(extra.stem not in sources,extra)
        sources[extra.stem]=extra.read_bytes()
    log=(proof/'记录/命题与公理.txt').read_text('utf-8-sig')
    rows=[ln.split('\t') for ln in log.splitlines() if '.lean\t' in ln]
    ok(len(rows)==279 and len(sources)==28,len(rows))
    deps={}
    for mod,data in sources.items():
        digest=hashlib.sha256(data).hexdigest()
        ok(any(l.startswith(digest+' ') and l.endswith(' '+mod+'.lean') for l in log.splitlines()),mod+' SHA-256')
        (root/(mod+'.lean')).write_bytes(data)
        deps[mod]=set(re.findall(r'^import\s+(\w+)',data.decode('utf-8-sig'),re.M))-{'Std'}
    for tag,file,num,name,ax in rows:
        source=sources[Path(file).stem].decode('utf-8-sig').splitlines()[int(num)-1]
        ok(re.match(r'^(theorem|lemma)\s+'+re.escape(name.split('.')[-1])+r'(?:[\s(:]|$)',source),name)
    def compile_(mod):
        msg=invoke(base+['-o',mod+'.olean',mod+'.lean'],root,env)
        ok('sorryAx' not in msg,mod)
    compiled=set()
    with ThreadPoolExecutor(max_workers=3) as pool:
        while len(compiled)<len(sources):
            stage=sorted(m for m in deps if m not in compiled and deps[m]<=compiled)
            ok(stage,'模块依赖未就绪')
            list(pool.map(compile_,stage))
            compiled.update(stage)
    print('全书 28 份证明源码，核对输入摘要后重新构建。',flush=True)
    for file in ('Show.lean','Counterexamples.lean'):
        ok((here/file).is_file(),file)
        if (here/file).exists():
            shutil.copyfile(here/file,root/file)
            result=invoke(base+[file],root,env)
            (root/(file+'.txt')).write_text(result+'\n','utf8')
            print(file,'通过。#print',len(re.findall('^#print ',(here/file).read_text('utf8'),re.M)),'#check',len(re.findall('^#check ',(here/file).read_text('utf8'),re.M)),'匿名测试',len(re.findall('^example ',(here/file).read_text('utf8'),re.M)),flush=True)
    for group,special,n in [('paper',False,269),('comparison',True,10)]:
        mods=sorted(m for m in sources if (m=='FactsComparison')==special)
        targets=[name for tag,file,num,name,ax in rows if Path(file).stem in mods]
        ok(len(set(targets))==len(targets)==n,(n,len(targets)))
        (root/(group+'.targets')).write_text('\n'.join(targets)+'\n','utf8')
        dump_types(root,base,env,mods,targets,group)
        data=root/(group+'.ndjson')
        cmd=[o.lean,'--run','Main.lean',*mods,'--',*targets]
        invoke(cmd,root,env,output=data)
        print(group,'模块',len(mods),'目标',n,'导出字节',data.stat().st_size,'SHA-256',sha(data),flush=True)
        axioms,num,line=scan(data,targets)
        if group=='paper':check_binding(data)
        print('逐名核验目标齐全且都带证明。目标与传递依赖中共',num,'条 theorem，公理',axioms,flush=True)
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
    p.add_argument('--nanoda',required=True,type=Path)
    p.add_argument('--export-source',required=True,type=Path)
    p.add_argument('--extra-path',action='append',default=[],type=Path)
    p.add_argument('--save',type=Path)
    args=p.parse_args()
    for name in ('lean','nanoda','export_source'):
        setattr(args,name,getattr(args,name).resolve(strict=True))
    args.extra_path=[e.resolve(strict=True) for e in args.extra_path]
    if args.save:
        args.save.mkdir(parents=True,exist_ok=False)
        build(args.save,args)
    else:
        with tempfile.TemporaryDirectory(prefix='paper-independent-') as root:
            build(Path(root),args)
