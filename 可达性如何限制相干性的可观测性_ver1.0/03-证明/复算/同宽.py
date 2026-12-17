"""庚附录。两区各 4r 根物理线，乙有 2r 条两线支路。
已知共同相位下的最优判别率。全部主要数值按整数 Walsh 变换重算。
"""
from fractions import Fraction as Q
from math import comb
from itertools import combinations
from 末段 import rank,words,physical,raw_terms,bin_decision
from 临界值 import enclose
if not __debug__:raise RuntimeError('请勿使用 -O')

def columns(r):
    return [0]+[1<<i for i in range(r)]+[3<<i for i in range(r-1)]

def trans(cols,r):
    return [sum(1<<i for i,v in enumerate(cols) if v>>j&1) for j in range(r)]

def diff(cols,z):
    a=0
    for i,v in enumerate(cols):
        if z>>i&1:a^=v
    return a

def syndrome(r,w):
    # 偶串 z 的相邻对支路部分是 w。单点与零列均被唯一决定。
    u=w^(w<<1)
    return (w.bit_count()&1)|(u<<1)|(w<<(r+1))

def gate_lower(r,d):
    # 所有不超过 k 个交叉门的正交列至多占前 k 层 Walsh 维数。
    assert 1<=d<=1<<r
    return sum(max(0,d-sum(comb(r,j) for j in range(k+1))) for k in range(r))

def wht(v):
    m=1
    while m<len(v):
        for j in range(0,len(v),m*2):
            for i in range(j,j+m):
                a,b=v[i],v[i+m]
                v[i],v[i+m]=a+b,a-b
        m*=2
    return v

def from_walsh(weights,den):
    # 变换后所有概率统一除以 N·den。对照是同一空间上的均匀分布。
    n=len(weights)
    assert weights[0]==den
    counts=wht(weights)
    assert min(counts)>=0 and sum(counts)==n*den
    return Q(1,2)+Q(sum(abs(x-den) for x in counts),4*n*den)

def rates(r,p):
    cols=columns(r)
    d=2*r
    # 甲动态的 X 读数分布。每个列的 Fourier 系数是正负号再乘噪声。
    num,den=((1-2*p)**4).as_integer_ratio()
    f=[num**k*den**(r-k) for k in range(r+1)]
    A=[f[s.bit_count()]*sum((-1)**((s&c).bit_count()) for c in cols) for s in range(1<<r)]
    # 乙静态的 X 读数。只取零核对应的 r-1 个独立校验。
    w,z=((1-2*p)**2).as_integer_ratio()
    g=[w**k*z**(d-k) for k in range(d+1)]
    B=[g[syndrome(r,v).bit_count()] for v in range(1<<(r-1))]
    return from_walsh(A,d*den**r),from_walsh(B,z**d)

def checks():
    for r in range(2,12):
        best=sorted(range(1<<r),key=int.bit_count)
        for d in sorted(set([1,r,r+1,2*r,2**r-1,2**r])):
            assert sum(c.bit_count() for c in best[:d])==gate_lower(r,d)
            if d>=r+1:assert rank(best[:d])==r and best[0]==0
        if r<=3:
            for d in range(1,(1<<r)+1):
                assert min(sum(c.bit_count() for c in group)
                           for group in combinations(range(1<<r),d))==gate_lower(r,d)
        cols=columns(r)
        assert len(set(cols))==2*r and rank(cols)==r and sum(c.bit_count() for c in cols)==gate_lower(r,2*r)==3*r-2
        rows=trans(cols,r)
        zlist=[syndrome(r,v) for v in range(1<<(r-1))]
        assert rank(zlist)==r-1 and len(set(zlist))==1<<(r-1)
        assert all(z.bit_count()%2==0 and diff(cols,z)==0 for z in zlist)
        assert min(z.bit_count() for z in zlist if z)==4
        if r<=7:
            assert set(zlist)=={z for z in range(1<<(2*r)) if z.bit_count()%2==0 and diff(cols,z)==0}
        assert rates(r,Q(0))==(1-Q(r,2**r),1-Q(1,2**r))
        assert rates(r,Q(1,2))==(Q(1,2),Q(1,2))
    print('最低门数、零核、最短 8 线、无噪声与完全翻相端点通过')
    # 直接偏迹。逐物理线体现 1100 / 0011 与 00 / 11 两种不同的编码。
    err=0
    for r in (2,3,4):
        rows=trans(columns(r),r)
        data=[words(r,2*r,rows,dy) for dy in (True,False)]
        A=(1<<(4*r))-1
        masks=[A,A<<(4*r)]
        raw=[[raw_terms(t,m) for m in masks] for t in data]
        for p in (Q(0),Q(1,100),Q(1,10),Q(1,2)):
            u,v=rates(r,p)
            for i in range(2):
                for j in range(2):
                    target=u if i==j==0 else v if i==j==1 else Q(1,2)
                    actual=.5+physical(raw[i][j],float(p))/2
                    err=max(err,abs(actual-float(target)))
    print('两区两支撑，逐线直接偏迹 48 项，最大误差',err)
    assert err<1e-12

def table():
    r=14
    assert gate_lower(r,2*r)==40
    print('菱形数',r,'甲乙各',4*r,'根线，40 个相位门。甲动态 / 乙静态，两弱区恒为一半')
    for p in (Q(0),Q(1,100),Q(1,20),Q(1,10),Q(1,4),Q(1,2)):
        u,v=rates(r,p)
        print('p =',p,enclose((u,u),15),enclose((v,v),15))
        if p==0:assert (u,v)==(Q(8185,8192),Q(16383,16384))
        if p==Q(1,10):
            assert Q(7364441995468,10**13)<u<Q(7364441995469,10**13)
            assert Q(6495249536351,10**13)<v<Q(6495249536352,10**13)
    # 只用互不相交的四支路校验。甲的保守保证来自最多两个负标签。
    r=3150
    used=0
    for i in range(0,r,3):
        z=(1<<(1+i))|(1<<(3+i))|(3<<(1+r+i))
        assert z.bit_count()==4 and used&z==0 and diff(columns(r),z)==0
        used|=z
    t=Q(4,5)**4
    b,j=bin_decision(r//3,(1+t*t)/2)
    a0=Q(1,2)
    # 在固定最多两个标签有负号时，删去两个位置。只用剩下 r-2 位的正号数下界。
    def less(n,u,k):
        c,d=u.numerator,u.denominator
        t=(d-c)**n;total=0;w=1
        for i in range(k):
            total+=t*w
            t,rem=divmod(t*c,d-c);assert rem==0
            w=w*(n-i)//(i+1)
        return Q(total,d**n)
    a=1-(less(r-2,(1+t)/2,1900)+1-less(r,a0,1900))/2
    assert a>1-Q(1,10**30) and b>Q(9968628,10**7)
    print('r = 3150，强区两项固定读法。动态甲 1900 次，误差上界',float(1-a),'静态乙',j,'次，胜率',enclose((b,b),10))

if __name__=='__main__':
    checks()
    table()
    print('OK')