"""用 Lean 4.27.0 重新编译并打印关键约束，可选用 Nanoda 重放。标准 Python。"""
from pathlib import Path
import tempfile, re, shutil, subprocess, os, hashlib, importlib.util, argparse
if not __debug__:raise SystemExit("请勿使用 -O")
home=Path(__file__).resolve().parent
base=home.parents[2]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean', type=Path, default=base/'.tools/lean-4.27.0-windows/bin/lean.exe')
parser.add_argument('--export',type=Path)
parser.add_argument('--nanoda',type=Path)
parser.add_argument('--mods',type=Path)
parser.add_argument('--driver',type=Path,default=home.parents[1]/'分支与终局_ver1.4/03-证明/内核/独立重放.py')
opt=parser.parse_args()
assert bool(opt.export)==bool(opt.nanoda)
lean=opt.lean.resolve(strict=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as t:
    root=Path(t).resolve()
    env={**os.environ,'LEAN_PATH':str(root)+(os.pathsep+str(opt.mods.resolve(strict=True)) if opt.mods else '')}
    def run(cmd):
        s=subprocess.run(list(map(str,cmd)),env=env,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        if s.returncode or "sorryAx" in s.stdout:raise RuntimeError(s.stdout)
        return s.stdout.strip()
    flags=[lean,'--trust=0','-DwarningAsError=true','-j2']
    print(run([lean,'--version']),' '.join(flags[1:]),flush=True)
    src=home/'ShortSignals.lean'
    assert not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe|opaque|extern)\b',src.read_text('utf8'))
    shutil.copyfile(src,root/src.name)
    run(flags+['-o','ShortSignals.olean',src.name])
    print(src.name,sha(src),flush=True)
    names=['ShortSignals.'+k for k in re.findall(r'^theorem (\w+)',src.read_text('utf8'),re.M)]
    print('public theorems',len(names))
    keys=['Table','weight','shared','layer','shortest','balanced','squareEigen']
    commands=['import ShortSignals']+['#print ShortSignals.'+k for k in keys]
    commands+=['#check '+k for k in names]+['#print axioms '+k for k in names]
    (root/'Read.lean').write_text('\n'.join(commands)+'\n','utf8')
    diag=run(flags+['Read.lean'])
    print(diag,flush=True)
    for name in names:
        match=re.search("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",diag)
        assert match and set((match[1] or '').split(', '))<={'','Classical.choice','Quot.sound','propext'}
    if opt.export:
        spec=importlib.util.spec_from_file_location('replay',opt.driver)
        m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
        nano=opt.nanoda.resolve(strict=True)
        print(m.invoke([nano,'--help'],root,env).splitlines()[0],sha(nano))
        for f,expect in [('Main.lean','bd8e350903f1382b25fe767f9086dd9882000f01085f7046ea06545e7848842a'),
                         ('Export.lean','c1c154a1b5d308acb6db78f9bfe8663c7f06c2e7ea288b31ff4e70f0225af704')]:
            assert m.linehash(opt.export/f)==expect
            shutil.copyfile(opt.export/f,root/f)
        run(flags+['-o','Export.olean','Export.lean'])
        data=root/'proofs.ndjson'
        m.invoke([lean,'--run','Main.lean','ShortSignals','--',*names],root,env,output=data)
        print("NDJSON SHA-256",sha(data))
        print("axioms, theorems incl. dependencies, lines",m.scan(data,names))
        print(m.checkfile(root,nano,data,env,targets=names))
