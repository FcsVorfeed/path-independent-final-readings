"""逐条检查论文的证明与计算。仅在临时目录中构建，默认输出到终端。
例 python -B -X utf8 核验.py --rounds 2
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
import os, re, shutil, subprocess, sys, argparse, platform

here=Path(__file__).resolve().parent
workspace=here.parents[2] if len(here.parents)>2 else here
allowed={'Quot.sound','Classical.choice','propext'}
def check(ok,msg):
    if not ok: raise RuntimeError(msg)
def run(cmd,cwd,env):
    p=subprocess.run([str(c) for c in cmd],cwd=cwd,env=env,stdin=subprocess.DEVNULL,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
    check(not p.returncode,p.stdout or cmd)
    return p.stdout.strip()
def modules():
    for f in sorted((here/'Lean').glob('*.lean')):
        yield ('独立对照' if f.stem=='FactsComparison' else '正文与附录'), f.stem, f.read_bytes()
def python_checks():
    files=sorted((here/'Python').glob('*.py'))
    check(len(files)==25, 'Python 程序数量')
    env={**os.environ,'PYTHONHASHSEED':'0','PYTHONDONTWRITEBYTECODE':'1','PYTHONUTF8':'1'}
    env.pop('PYTHONOPTIMIZE',None)
    def job(f):
        return '== '+f.name+' ==\n'+run([sys.executable,'-B','-X','utf8',f.name],f.parent,env)
    with ThreadPoolExecutor(max_workers=3) as pool:
        workers={f:pool.submit(job,f) for f in sorted(files,key=lambda x:x.name not in ('netverify.py','depth4.py','policies.py'))}
        return '\n'.join(workers[f].result() for f in files)
def lean_checks(lean,sources):
    with TemporaryDirectory(prefix='paper-proof-') as tmp:
        root=Path(tmp)
        env={**os.environ,'LEAN_PATH':tmp}
        base=[lean,'--trust=0','-DwarningAsError=true','-j2']
        groups={}
        deps={}
        declarations={}
        for tag,mod,data in sources:
            check(mod not in groups,mod)
            groups[mod]=tag
            (root/(mod+'.lean')).write_bytes(data)
            src=data.decode('utf-8-sig')
            check(not re.search(r'^\s*(axiom|opaque|unsafe|postulate)\b|\b(sorry|admit|native_decide)\b',src,re.M),mod)
            deps[mod]=set(re.findall(r'^import\s+(\w+)',src,re.M))-{'Std'}
            declarations[mod]=[]
            ns=None
            for i,l in enumerate(src.splitlines(),1):
                if l.startswith('namespace '):
                    ns=l.split()[1]
                if m:=re.match(r'^(?:theorem|lemma)\s+([^\s(:]+)',l):
                    check(ns,mod)
                    declarations[mod].append((ns+'.'+m[1],i))
            check(declarations[mod],mod)
        def build(m):
            text=run(base+['-o',m+'.olean',m+'.lean'],root,env)
            check(not any(bad in text for bad in ['sorryAx','warning:','error:']),text)
        done=set()
        with ThreadPoolExecutor(max_workers=3) as pool:
            while len(done)<len(groups):
                nxt=sorted(m for m in groups if m not in done and deps[m]<=done)
                check(nxt,'无法安排依赖 '+str(deps))
                list(pool.map(build,nxt))
                done.update(nxt)
        results=[]
        for special in (False,True):
            # FactsComparison 自带 Facts.join 的独立副本，因此与主模块分开导入。
            selected=sorted(m for m in groups if (m=='FactsComparison')==special)
            ordered=[(m,name,line) for m in selected for name,line in declarations[m]]
            names=[n for m,n,l in ordered]
            check(len(names)==len(set(names)),names)
            commands=['import '+m for m in selected]+['#print axioms '+n for n in names]
            (root/'Verify.lean').write_text('\n'.join(commands)+'\n','utf8')
            text=run(base+['Verify.lean'],root,env)
            rows=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",text,re.M)
            check(len(rows)==len(ordered),str(len(rows))+' / '+str(len(ordered))+'\n'+text[-800:])
            ax=dict(rows)
            for mod,name,line in ordered:
                check(name in ax,name)
                args=sorted({x.strip() for x in ax[name].split(',') if x.strip()})
                check(set(args)<=allowed,name+'  '+str(args))
                results.append((groups[mod],mod+'.lean',str(line),name,','.join(args) or '无'))
        totals=Counter(t for t,*_ in results)
        clean=Counter(t for t,*_,a in results if a=='无')
        check(totals['独立对照']==10 and totals['正文与附录']==269,totals)
        for nfile in ('Counterexamples.lean','Show.lean'):
            shutil.copyfile(here/'内核'/nfile,root/nfile)
            diag=run(base+[nfile],root,env)
            check(not any(bad in diag for bad in ['sorryAx','warning:','error:']),diag)
        note=['Lean 源码从空目录构建后另起进程导入，逐项打印公理依赖。',' '.join(base[1:]),
              '允许的标准公理 '+', '.join(sorted(allowed))]
        for tag in sorted(totals):
            note.append(f'{tag}　{totals[tag]} 条，零公理 {clean[tag]} 条')
        note+=['FactsComparison 独立声明的 10 条中含重复的 Facts.join。各组不能相加当作不同成果数。','',
               '分组\t源码\t起始行\t公开名称\t公理依赖']
        return '\n'.join(note+['\t'.join(r) for r in sorted(results,key=lambda r:(r[0],r[1],int(r[2])))])
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',type=Path)
    ap.add_argument('--rounds',type=int,default=1)
    group=ap.add_mutually_exclusive_group()
    group.add_argument('--python-only',action='store_true')
    group.add_argument('--lean-only',action='store_true')
    args=ap.parse_args()
    if args.rounds<1: ap.error('轮数至少为 1')
    print('Python',platform.python_version(),flush=True)
    if not args.python_only:
        default=workspace/'.tools/lean-4.27.0-windows/bin/lean.exe'
        lean=args.lean or os.getenv('LEAN_EXE') or (default if default.is_file() else shutil.which('lean'))
        if not lean: ap.error('请用 --lean 指定 Lean 4.27.0 可执行文件')
        lean=Path(lean).resolve(strict=True)
        print(run([lean,'--version'],here,os.environ),flush=True)
        sources=list(modules())
        check(len(sources)==28, '缺文件')
        for tag,mod,data in sources:
            print(sha256(data).hexdigest(),tag,mod+'.lean')
    if not args.lean_only:
        for p in sorted((here/'Python').glob('*.py')):
            print(sha256(p.read_bytes()).hexdigest(),p.name)
    first=None
    for i in range(args.rounds):
        blocks=[]
        if not args.python_only: blocks.append(lean_checks(lean,sources))
        if not args.lean_only: blocks.append(python_checks())
        text='\n\n'.join(blocks)
        if first is None:
            first=text
            print(text,flush=True)
        check(text==first,'复跑结果有差异')
        print('Round',i+1,'OK. SHA-256',sha256(text.encode()).hexdigest(),flush=True)
