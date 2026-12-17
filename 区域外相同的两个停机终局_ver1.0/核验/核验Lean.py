"""标准 Python。--lean 指定 Lean 4.27.0，--nanoda 和 --export 指定可选外部证明检查器。
只在临时目录构建，不需要原稿的 .olean 缓存。"""
from pathlib import Path
import tempfile, re, argparse, shutil, subprocess, os, hashlib, importlib.util
if not __debug__:raise SystemExit("勿用 -O")
home=Path(__file__).resolve().parent
proof=home.parents[1]/"分支与终局_ver1.4/03-证明"
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean', type=Path, default=shutil.which('lean') or home.parents[2]/'.tools/lean-4.27.0-windows/bin/lean.exe')
parser.add_argument('--export',type=Path)
parser.add_argument('--nanoda',type=Path)
parser.add_argument('--mods',type=Path)
opt=parser.parse_args()
assert bool(opt.export)==bool(opt.nanoda)
lean=opt.lean.resolve(strict=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
files=['Endpoint','EdgeLift','Counting','Paths','Coherence','ReachCoh','LocalDiff']
manifest={l.split('  ',1)[1]:l.split('  ',1)[0] for l in (proof.parent/'SHA256SUMS.txt').read_text('utf-8-sig').splitlines()}
with tempfile.TemporaryDirectory() as t:
    root=Path(t).resolve()
    env={**os.environ,'LEAN_PATH':str(root)+(os.pathsep+str(opt.mods.resolve(strict=True)) if opt.mods else '')}
    def run(cmd):
        s=subprocess.run(list(map(str,cmd)),env=env,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        if s.returncode or "sorryAx" in s.stdout:raise RuntimeError(s.stdout)
        return s.stdout.strip()
    base=[lean,'--trust=0','-DwarningAsError=true','-j2']
    print(run([lean,'--version']),' '.join(base[1:]),flush=True)
    for stem in files:
        file=stem+'.lean'
        src=(home/file if stem in ('LocalDiff','ReachCoh') else proof/'Lean'/file)
        if stem=='ReachCoh':assert sha(src)=='471a4c5f259a6b53d2c3d77ea4562dabfa884d35c534cd633040ed43a8abfc15'
        elif stem!='LocalDiff':assert sha(src)==manifest['03-证明/Lean/'+file]
        else:assert not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe|opaque|extern)\b',src.read_text('utf8'))
        shutil.copyfile(src,root/file)
        run(base+['-o',stem+'.olean',file])
        print(stem,sha(src),flush=True)
    names=['LocalDiff.'+name for name in re.findall(r'^theorem (\w+)',(root/'LocalDiff.lean').read_text('utf8'),re.M)]
    print("public theorems",len(names))
    keys=['Few','Compress','Span','Lamps','one']
    commands=['import LocalDiff','#print Paths.Terminal','#print Paths.Route','#print Paths.Family','#print ReachCoh.HasDifference','#print ReachCoh.Collision','#print Coherence.outside','#print Coherence.kernel']
    commands+=['#print LocalDiff.'+k for k in keys]+['#check '+k for k in names]+['#print axioms '+k for k in names]
    (root/'Read.lean').write_text('\n'.join(commands)+'\n','utf8')
    diag=run(base+['Read.lean'])
    print(diag,flush=True)
    for name in names:
        match=re.search("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",diag)
        assert match and set((match[1] or '').split(', '))<={'','Classical.choice','Quot.sound','propext'}
    if opt.export:
        spec=importlib.util.spec_from_file_location('replay',proof/'内核/独立重放.py')
        m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
        nano=opt.nanoda.resolve(strict=True)
        print(m.invoke([nano,'--help'],root,env).splitlines()[0],sha(nano))
        for f,expect in [('Main.lean','bd8e350903f1382b25fe767f9086dd9882000f01085f7046ea06545e7848842a'),
                         ('Export.lean','c1c154a1b5d308acb6db78f9bfe8663c7f06c2e7ea288b31ff4e70f0225af704')]:
            assert m.linehash(opt.export/f)==expect
            shutil.copyfile(opt.export/f,root/f)
        run(base+['-o','Export.olean','Export.lean'])
        data=root/'proofs.ndjson'
        m.invoke([lean,'--run','Main.lean','LocalDiff','--',*names],root,env,output=data)
        print("NDJSON SHA-256",sha(data))
        print("axioms, theorems incl. dependencies, lines",m.scan(data,names))
        print(m.checkfile(root,nano,data,env,targets=names))
