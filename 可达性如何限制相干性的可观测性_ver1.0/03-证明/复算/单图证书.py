"""甲 23–24 单图证书的轻量复核，及从具体物理掩码生成最优读数校验。
用 --rust 会从源码运行完整固定图验证。缺省只重新算控制端与两侧有理数界，
并核对已记录的 Rust 数字和输入摘要。标准库足够。"""
import argparse
import hashlib
import subprocess
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import random

if not __debug__:raise RuntimeError("不要使用 -O")
ROOT=Path(__file__).resolve().parents[2]
path=ROOT/'04-实验/千段相位表.txt'
RUST=Path(__file__).with_name('见证.rs')
SCALE=1<<48
MNUM=284809388020957
SHA='ee490b84c68cd1bf79517646202cb3a35a1369fb9e958d8298c142e3ceb1c3d6'
MREV=284809388020818
def readfile():
    a=path.read_text('utf-8-sig')
    assert hashlib.sha256(a.encode('utf8')).hexdigest()==SHA
    v=[tuple(map(int,z.split())) for z in a.splitlines() if z and z[0]!='#']
    assert len(v)==1000 and all(0<=x<4096 and 0<=y<4096 for x,y in v)
    return v

def overlap(v,i,j):
    if i==j:return 0
    if i>j:i,j=j,i
    return (v[i][0]&v[j][1]).bit_count()&1

def graph(v):
    n=len(v);A=[0]*n
    for i in range(n):
        for j in range(i+1,n):
            if overlap(v,i,j):
                A[i]|=1<<j
                A[j]|=1<<i
    return A

def pivots(vectors):
    B={}
    for mask,desc in vectors:
        while mask:
            j=mask.bit_length()-1
            if j not in B:
                B[j]=(mask,desc)
                break
            u,d=B[j]
            mask^=u;desc^=d
        if not mask:yield desc

def checks(A,mask):
    # mask 中每个数字是四根线的可见位图。只有 F 和 H 参与二元秩。
    F=[i for i,m in enumerate(mask) if m==15]
    H=sum(1<<i for i,m in enumerate(mask) if m==0)
    parity=list(pivots((A[i]&H,1<<i) for i in F))
    for c in parity:
        assert c and not any((row&c).bit_count()%2 for i,row in enumerate(A) if H>>i&1)
    return parity

def score(A,seed=77):
    # 同一批 4000 个独立均匀数的可复现实例。只作演示，不用样本估计总体概率。
    rand=random.Random(seed)
    draw=[rand.randrange(20) for _ in range(4*len(A))]
    for threshold in (9,11):
        mask=[sum((draw[i+j]<threshold)<<j for j in range(4)) for i in range(0,len(draw),4)]
        B=checks(A,mask)
        print('单例，仅供对照',threshold/20,'完整、隐藏、其余',
              mask.count(15),mask.count(0),len(mask)-mask.count(0)-mask.count(15),
              '独立校验',len(B),'猜错率 2^(-%d)'%(1+len(B)))

def sweep(n,b,f,h,D,mul,tail=None):
    """用大整数直接处理甲 17 的计数。mul=2,0,1 分别给 E2^δ、零亏空、指定上尾的原始计数。"""
    if tail is None:tail=0;collapse=True
    else:collapse=False
    rows=[[0]*(2*b+1) for _ in range(tail+1)]
    rows[0][b]=1
    for _ in range(n):
        step=[[0]*(2*b+1) for _ in rows]
        for k,row in enumerate(rows):
            for z,m in enumerate(row):
                if not m:continue
                step[k][z]+=m*(D-f-h)
                step[k][max(z-1,0)]+=h*m
                if z<2*b:step[k][z+1]+=f*m
                elif collapse:step[0][z]+=f*m*mul
                elif k<tail:step[k+1][z]+=f*m
        rows=step
    if collapse:
        return Q(sum(a*mul**max(0,z-b) for z,a in enumerate(rows[0])),D**n)
    return Q(sum(a for k,row in enumerate(rows) for z,a in enumerate(row) if k+max(0,z-b)<=tail),D**n)

def minus_half_moment(n,b,f,h,D):
    # 所有转移的公共分母改为 2D。上越界折半时保持分子不翻倍。
    a=[0]*(2*b+1);a[b]=1
    for _ in range(n):
        w=[0]*len(a)
        for j,x in enumerate(a):
            w[j]+=2*(D-f-h)*x
            w[max(0,j-1)]+=2*h*x
            w[min(2*b,j+1)]+=(1 if j==2*b else 2)*f*x
        a=w
    return Q(sum(v<<(b-max(0,j-b)) for j,v in enumerate(a)),((2*D)**n)<<b)

def show(x,up=False,n=13):
    k=10**n
    j=-(-x*k//1) if up else x*k//1
    return f'{j//k}.{j%k:0{n}d}'
def bounds(Rnum):
    p=(1000,12,9**4,11**4,20**4)
    e=sweep(*p,2);z=sweep(*p,0)
    small=sweep(1000,12,11**4,9**4,20**4,1,tail=15)
    base=1-minus_half_moment(*p)/2
    maxmean=Q(Rnum,SCALE)
    err=maxmean-e
    assert err>=0
    print('45% 的 E 2^δ 下界',show(e),'δ=0 概率下界',show(z))
    print('45% 的图自身 E 2^k 上界',show(maxmean,True),'P_δ 上界',show(base,True))
    print('55% δ≤15 概率上界',show(small,True))
    print('45% 不可辨概率下界',show(z-err))
    print('45% 判别率上界',show(base+err/4,True))
    print('55% 判别率下界',show(1-minus_half_moment(1000,12,11**4,9**4,20**4)/2))
    print('同一公开相位表，嵌套观测联合概率下界',show(z-err-small))
    assert z-err-small>Q(996,1000)
    assert base+err/4<Q(50075163,10**8)

def verify_brute(executable,where):
    # 遍历真正的 3^n 掩码，用核的基数验算 Rust 递推的向上取整。
    rng=random.Random(788)
    rows=0
    for b in (1,2,3):
        files=[];expected=[]
        for n in range(1,7):
            u=[(rng.randrange(1<<b),rng.randrange(1<<b)) for _ in range(n)]
            file=where/('u%d_%d.txt'%(b,n))
            file.write_text(''.join('%d %d\n'%x for x in u),'ascii')
            files.append(file)
            A=graph(u)
            weight=0
            for mask in product([0,15,4],repeat=n):
                s=len(checks(A,mask))
                a=mask.count(15);h=mask.count(0)
                weight+=9**(4*a)*11**(4*h)*(20**4-9**4-11**4)**(n-a-h)*(1<<s)
            expected.append(Q(weight,(20**4)**n))
        out=subprocess.check_output([executable,str(b),*files],text=True)
        for line,e in zip(out.splitlines(),expected,strict=True):
            num=int(line.split('<= ')[1].split('/')[0])
            assert 0<=Q(num,SCALE)-e<Q(1,10**10)
            rows+=1
    print('18 张小图，整数上包络逐个核对全部掩码，通过。',rows)

def verify(v):
    with TemporaryDirectory(prefix='observable-witness-') as tmp:
        where=Path(tmp)
        import os
        exe=where/('cert.exe' if os.name=='nt' else 'cert')
        subprocess.run([os.environ.get('RUSTC','rustc'),'--edition=2021','-C','opt-level=3','-C','target-cpu=native',
                        '--crate-name','cert',RUST,'-o',exe],check=True)
        verify_brute(exe,where)
        rev=where/'reverse.txt'
        rev.write_text(''.join('%d %d\n'%(y,x) for x,y in v[::-1]),encoding='ascii')
        # 路径可含中文。写入无 BOM、固定 LF 的临时副本后调用。
        raw=where/'forward.txt'
        raw.write_text(path.read_text('utf-8-sig'),encoding='ascii',newline='\n')
        answers=[]
        with subprocess.Popen([exe,'12',raw,rev],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                print(line.split(' file=')[0],flush=True)
                answers.append(int(line.split('<= ')[1].split('/')[0]))
            assert proc.wait()==0
        assert answers==[MNUM,MREV]
        print('按正反方向各做一次 1000×2^24 个边界字的严格上取整，分子吻合。')

if __name__=='__main__':
    pg=argparse.ArgumentParser(description=__doc__)
    pg.add_argument('--rust',action='store_true')
    args=pg.parse_args()
    uv=readfile()
    print('相位表 LF SHA256',SHA)
    A=graph(uv)
    print('相位图的边数',sum(r.bit_count() for r in A)//2)
    # 实际切割秩，从前缀的过去列投影到未来。每个切口扫描已约化的生成集。
    basis={};ranks=[];kernel=[]
    for i,R in enumerate(A):
        B={}
        def add(x):
            x&=~((1<<(i+1))-1)
            while x:
                j=x.bit_length()-1
                if j in B:x^=B[j]
                else:B[j]=x;break
        for row in basis.values():add(row)
        kernel.append(int(len(basis)>len(B)))
        add(R);basis=B
        ranks.append(len(B))
    print('二元交叉矩阵最大秩',max(ranks),'终点',ranks[-1])
    assert max(ranks)==12 and ranks[-1]==0
    if args.rust:verify(uv)
    else:print('轻量核验，使用原记录的上界分子。带 --rust 可从源码重跑边界字扫描。')
    bounds(min(MNUM,MREV))
    score(A)
    print('OK')
