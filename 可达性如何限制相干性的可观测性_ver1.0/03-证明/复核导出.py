"""只查随稿内核导出。必备 Python 标准库，--nanoda 另指定独立检查器。
这一步不编译源码。需新编译或检查源码与导出的一致性时再用 核验Lean.py。
"""
import argparse,os,tempfile,shutil,lzma
from pathlib import Path
from 核验Lean import ok,sha,entries,scan,checkfile,allowed
base=Path(__file__).resolve().parent
logs=base/'记录'/'Lean'
wanted="bf0cdcd6371366053a3b78ef592f912e71162d70a397340f54ab47aabba1aef8"

def main(nanoda):
    records,defs=entries()
    ok(len(records)==133 and len(defs)==97,'条目数改变')
    index='\n'.join('%s:%d  %s'%(f,n,name) for name,f,n in records)
    ok(index== (logs/'Index.txt').read_text('utf8').strip(),'命题和索引不一致')
    targets=[r[0] for r in records]
    ledger=(logs/'独立内核.txt').read_text('utf-8-sig').splitlines()
    for p in sorted((base/'Lean').glob('*.lean')):
        ok(sha(p)+' '+p.name in ledger,'源码在核验后发生字节变化 '+p.name)
    print('源码 SHA-256 与上次独立核验日志相符。目标数',len(targets),'定义数',len(defs))
    with tempfile.TemporaryDirectory(prefix='phase-check-') as d:
        root=Path(d).resolve()
        out=root/'Results.ndjson'
        with lzma.open(logs/'Results.ndjson.xz','rb') as f,out.open('wb') as g:
            shutil.copyfileobj(f,g,length=1<<20)
        ok(out.stat().st_size==151830494 and sha(out)==wanted,'导出字节变化')
        axioms,count,lines=scan(out,targets)
        ok(axioms==allowed and count==19699,'声明数变化')
        print('展开后导出 SHA-256',sha(out))
        print('逐名检查有命题和证明项。共',count,'条 theorem，公理',axioms)
        if not nanoda:
            print('结构、数量和文件摘要一致。未调用内核。')
            return
        env=os.environ.copy()
        report=checkfile(root,nanoda,out,env,targets=targets)
        print(report)
        ok(report=='Checked 28153 declarations with no errors','总声明数变化')
        for f in ('control.ndjson','control-mismatch.ndjson'):
            shutil.copyfile(logs/f,root/f)
            scan(root/f,['one_eq','two_eq'])
        print('对照原件',checkfile(root,nanoda,root/'control.ndjson',env))
        failure=checkfile(root,nanoda,root/'control-mismatch.ndjson',env,expect_error=True)
        ok('self.def_eq' in failure and 'tc.rs' in failure,failure)
        print('改换证明的阴性对照被独立检查器拒绝。')
        print('OK')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--nanoda',type=Path,help='nanoda_bin 0.4.33 可执行文件的路径')
    args=p.parse_args()
    main(args.nanoda.resolve(strict=True) if args.nanoda else None)

