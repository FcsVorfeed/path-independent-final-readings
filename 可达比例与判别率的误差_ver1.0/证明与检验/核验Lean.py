"""只在临时目录构建。普通检查只需标准 Lean 4.27.0。可选第二内核需要导出器和原版辅助脚本。"""
from pathlib import Path
import tempfile, re, argparse, shutil, subprocess, os, hashlib, importlib.util
if not __debug__:raise SystemExit("勿用 -O")
home=Path(__file__).resolve().parent
proof=home.parents[1]/"分支与终局_ver1.4/03-证明"
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean', type=Path, default=home.parents[2]/'.tools/lean-4.27.0-windows/bin/lean.exe')
parser.add_argument('--export',type=Path)
parser.add_argument('--nanoda',type=Path)
parser.add_argument('--mods',type=Path)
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
    base=[lean,'--trust=0','-DwarningAsError=true','-j2']
    print(run([lean,'--version']),' '.join(base[1:]),flush=True)
    src=home/'Density.lean'
    txt=src.read_text('utf-8-sig')
    assert not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe|opaque|extern)\b',txt)
    shutil.copyfile(src,root/'Density.lean')
    run(base+['-o','Density.olean','Density.lean'])
    print(src.name,sha(src),flush=True)
    names=['Density.'+name for name in re.findall(r'^theorem (\w+)',txt,re.M)]
    print("public theorems",len(names))
    keys=['Rows','widths','occupied','boxes','ordered','squares','extra','dispersion']
    commands=['import Density']+['#print Density.'+k for k in keys]
    commands+=['#check '+k for k in names]+['#print axioms '+k for k in names]
    (root/'Read.lean').write_text('\n'.join(commands)+'\n','utf8')
    diag=run(base+['Read.lean'])
    print(diag,flush=True)
    for name in names:
        match=re.search("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",diag)
        assert match and set((match[1] or '').split(', '))<={'','Classical.choice','Quot.sound','propext'}
    # 独立地提交三条错误命题。只接受由反例归约失败给出的拒绝。
    for false in ['Density.ordered [[true,false,true]] = 2',
                  'Density.occupied [1,3] * Density.occupied [1,3] = Density.boxes [1,3] * Density.squares [1,3]',
                  'Density.extra 1 [0,2] = 0']:
        (root/'Reject.lean').write_text('import Density\nexample : '+false+' := by decide\n','utf8')
        z=subprocess.run(list(map(str,base+['Reject.lean'])),env=env,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        assert z.returncode and 'decide' in z.stdout and ('false' in z.stdout or 'isFalse' in z.stdout),z.stdout
        print('反例被拒',false)
    if opt.export:
        spec=importlib.util.spec_from_file_location('replay',proof/'内核/独立重放.py')
        m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
        nano=opt.nanoda.resolve(strict=True)
        print(m.invoke([nano,'--help'],root,env).splitlines()[0],sha(nano),flush=True)
        for f,expect in [('Main.lean','bd8e350903f1382b25fe767f9086dd9882000f01085f7046ea06545e7848842a'),
                         ('Export.lean','c1c154a1b5d308acb6db78f9bfe8663c7f06c2e7ea288b31ff4e70f0225af704')]:
            assert m.linehash(opt.export/f)==expect
            shutil.copyfile(opt.export/f,root/f)
        run(base+['-o','Export.olean','Export.lean'])
        data=root/'proofs.ndjson'
        m.invoke([lean,'--run','Main.lean','Density','--',*names],root,env,output=data)
        print("NDJSON SHA-256",sha(data),flush=True)
        print("axioms, theorems incl. dependencies, lines",m.scan(data,names),flush=True)
        print(m.checkfile(root,nano,data,env,targets=names))
