"""从任意工作目录重新运行随稿计算，默认不改写任何记录。
使用 --rust 从见证.rs 重跑千段整数扫描。--save 另存到尚不存在的目录。
Lean 及独立内核有单独入口。
"""
import os,sys,subprocess,hashlib,tempfile,argparse
from pathlib import Path
here=Path(__file__).resolve().parent
folder=here/'复算'
names='反转 末段 末段盲测 同宽 任意终局 同均值 同表 共用盲测 等分 三等分交叉核验 临界值 分块 区间 有限长度 合流 弱预算 过程 盲测 五份 单图证书'.split()
def checks(args):
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        raise RuntimeError('不要使用 Python -O 和 PYTHONOPTIMIZE，核验依赖断言。')
    import numpy as np,sympy as sp
    print('Python',sys.version.split()[0],'NumPy',np.__version__,'SymPy',sp.__version__,flush=True)
    assert set(names)=={p.stem for p in folder.glob('*.py') if p.stem!='network'}
    dest=args.save
    if dest:
        dest=dest.resolve()
        dest.mkdir(parents=True,exist_ok=False)
    env={**os.environ,'OPENBLAS_NUM_THREADS':'1','PYTHONIOENCODING':'utf-8','PYTHONUTF8':'1'}
    digest='2dbf46f9a3864ba66a05747cbc456b082463e25e9e04384c8b1c26c9b5ee420e'
    with tempfile.TemporaryDirectory(prefix='phase-observation-') as tmp:
        for i,name in enumerate(names,1):
            rust=args.rust and name=='单图证书'
            cmd=[sys.executable,'-B','-X','utf8',str(folder/(name+'.py'))]+(['--rust'] if rust else [])
            print('[%02d/%02d]'%(i,len(names)),name+('（含 Rust 全部扫描）' if rust else ''),end=' ',flush=True)
            p=subprocess.run(cmd,env=env,cwd=Path(tmp).resolve(),capture_output=True,text=True,encoding='utf8',errors='replace')
            if p.stderr.strip() and p.returncode==0:
                print('工具诊断',p.stderr.strip(),file=sys.stderr,flush=True)
            if p.returncode!=0 or not p.stdout.strip().endswith('OK'):
                print(p.stdout[-1200:]);print(p.stderr[-1800:],file=sys.stderr)
                raise RuntimeError(name+' 核验未通过')
            if name in ['等分','三等分交叉核验']:assert digest in p.stdout
            if rust:assert '284809388020818/281474976710656' in p.stdout
            data=p.stdout.replace('\r\n','\n').encode('utf8')
            if dest:(dest/(name+'.txt')).write_bytes(data)
            ref=(here/'记录'/(name+'.txt')).read_text('utf-8-sig').encode('utf8')
            report='与记录相同' if ref==data else '输出格式或精度有差异，详查保存结果'
            if name=='单图证书' and not rust:report='复用了千段整数扫描结果'
            print('通过',report,'输出摘要',hashlib.sha256(data).hexdigest()[:16],flush=True)
    print('全部核验通过。'+('已重算千段见证。' if args.rust else '千段边界字扫描可加 --rust 复核。'))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--save',type=Path)
    p.add_argument('--rust',action='store_true')
    checks(p.parse_args())

