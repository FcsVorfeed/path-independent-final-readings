"""从真实动作独立枚举。0 是出口点，出口线最后一位。Python + NumPy，勿用 -O。"""
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
from random import Random
import numpy as np
if not __debug__:raise RuntimeError("请勿使用 -O")

def bitpos(s):
    while s:
        i=s&-s
        yield i.bit_length()-1
        s^=i

def subsets(s):
    a=s
    while True:
        yield a
        if not a:break
        a=(a-1)&s

def run(n,e,b):
    moves=[[] for _ in range(n)]
    h=[0]*n; h[0]=1
    for level in range(1,n+1):
        for u,v in e:
            if h[u]==level and not h[v]:h[v]=level+1
            if h[v]==level and not h[u]:h[u]=level+1
    if 0 in h:return
    for i,(u,v) in enumerate(e):
        if h[u]==h[v]:continue
        if h[u]<h[v]:u,v=v,u
        moves[u].append((1<<i,(1<<u)|(1<<v)))
    moves[0].append((1<<len(e),1))
    T=set();seen=set();A=0
    todo=[(0,b)]
    while todo:
        state=todo.pop()
        if state in seen:continue
        seen.add(state)
        t,bad=state
        A|=t
        if not bad:T.add(t)
        for u in bitpos(bad):
            for w,z in moves[u]:todo.append((t^w,bad^z))
    A&=(1<<len(e))-1
    # 选一棵下降树，独立造出基本圈；不从 T 的差生成静态表。
    path=[0]*n;chords=[]
    for u in sorted(range(1,n),key=h.__getitem__):
        opts=[(w,(z^(1<<u)).bit_length()-1) for w,z in moves[u] if w&A]
        if not opts:continue
        w,v=opts[0]
        path[u]=w^path[v]
        for x,y in opts[1:]:chords.append(path[u]^x^path[y])
    cycle={0}
    for c in chords:cycle|={z^c for z in cycle}
    assert len(cycle)==1<<len(chords)
    root=min(T)
    full={root^z for z in cycle}
    assert T<=full
    return T,A,full,chords

def diff(T,S):
    u=sorted({t&S for t in T});h=sorted({t&~S for t in T})
    M=np.array([[(x|y) in T for y in h] for x in u],float)
    R=M@M.T/len(T)
    return u,h,R,np.diag(np.diag(R))
def tr(X):
    return float(np.abs(np.linalg.eigvalsh(X)).sum()/2)
def close(a,b):
    assert abs(a-b)<3e-11,(a,b)

def one_hole(G,L):
    if G==1:return 0.
    # 用有理化形式避免数值相消。返回 2 N E。
    b=2*(G-1)*(2*L-1)/(L*G+((L*(G-2))**2+4*(G-1)*(L-1)**2)**.5)
    return b-(G-1)/G

def verify(T,full,S,st,noise=False):
    N=len(T);M=len(full);a=F(N,M)
    root=min(full)
    C={x^root for x in full if (x^root)&~S==0}
    G=len(C); H=M//G; L=sum((x^root)&S==0 for x in full)
    ds=Counter(x&~S for x in T)
    R=len(ds);Q=sum(x*x for x in ds.values())
    assert R<=H and max(ds.values())<=G and M==G*H
    j,r=divmod(N,H)
    assert Q>=H*j*j+(2*j+1)*r
    assert N*G-Q<=(G-1)*(M-N)
    assert N*G-Q<=N*G*(1-a)
    assert (H*Q==N*N)==(R==H and len(set(ds.values()))==1)
    x0=F(Q,N*G)
    z=sum(F(x,N)**2 for x in ds.values())
    assert a==x0/(H*z)
    st['观察区域']+=1
    if G==1:
        assert Q==N
        return
    st['有圈']+=1
    u,h,U,V=diff(T,S)
    X=U-V
    proj=np.array([[(x^y) in C for y in u] for x in u],float)/G
    close(np.trace(proj@U),float(x0))
    close(np.trace(proj@V),1/G)
    D=tr(X);E=(1-1/G-D)/2
    gap=D-x0+1/G
    close(1-float(a),2*E+float(x0-a)+gap)
    assert gap>=-1e-11 and E>=-1e-11
    assert 2*E+1e-11>=R/N-1/G
    if L==1:
        st['隐藏无圈']+=1
        close(2*E,R/N-1/G)
        if M-N<G:
            close(float(a),1/(1+2*G*E))
            st['少于一组反演']+=1
    if M-N==1:
        st['恰缺一表']+=1
        close(2*N*E,one_hole(G,L))
    if M>N and abs(2*E-1+float(a))<1e-10:
        st['非满取等']+=1
        if D>1e-10:st['正差取等']+=1
    if noise:
        # 三个任意相位掩码加零掩码，非均匀、有相关；再测独立同率噪声。
        ix=sorted(C)
        sz=max(full).bit_length()+1
        rnd=Random(M*39+N*175+S)
        flips=[0]+[rnd.getrandbits(sz)&S for _ in range(3)]
        def char(d):
            return sum(w*(-1)**((e&d).bit_count()) for w,e in zip((.43,.29,.17,.11),flips))
        for f in [char,lambda d:(.6)**d.bit_count()]:
            noisy=X*np.array([[f(v^w) for v in u] for w in u])
            ref=np.array([[f(v^w) if v!=w else 0 for v in ix] for w in ix])/G
            d=tr(noisy);ds0=tr(ref)
            assert -2e-11<=ds0-d<=1-float(x0)+2e-11
            assert d<=D+1e-11 and ds0<=1-1/G+1e-11
            assert d+2e-11>=(2*float(a)-1)*ds0
            st['噪声']+=1
    return E,D,ds

def family(n,e,b,small,st,rnd):
    r=run(n,e,b)
    if r is None:return False
    T,A,full,chords=r
    st['起点']+=1
    N=len(T);M=len(full)
    size=sum(sum((x^c) not in T for x in T) for c in chords)
    assert size*M>=2*N*(M-N)
    # 两侧分别核对边等周界。采用浮点对数仅作检验。
    from math import log2
    assert size+1e-9>=N*log2(M/N)
    if N<M:assert size+1e-9>=(M-N)*log2(M/(M-N))
    assert (size==0)==(M==N)
    if small:
        for S in subsets(A):verify(T,full,S,st)
    else:
        assert M<=512
        obs={A,A&rnd.getrandbits(len(e))}
        for c in chords[:3]:obs.add(c)
        for S in sorted(obs):
            verify(T,full,S,st,True)
    return True

def examples():
    # 三条支路中只看前两条的四根线。三表、四个静态解。
    e=[(4,i) for i in (1,2,3)]+[(i,0) for i in (1,2,3)]
    T,A,F0,basis=run(5,e,16)
    S=27
    assert len(T)==3 and len(F0)==4
    u,h,P,Q=diff(T,S)
    close((1+tr(P-Q))/2,2/3)
    print('三支路，N=3, M=4, 隐藏组',sorted(Counter(x&~S for x in T).values()),'P=',(1+tr(P-Q))/2)
    # 可见独立菱形加一或两个隐藏模块。共同出口点固定为0。
    for m in range(1,3):
        e=[(3,1),(3,2),(1,0),(2,0)]
        hi=lo=1<<3;switch=0
        for j in range(m):
            X,Y,B,U,V,W,C,D=[4+8*j+t for t in range(8)]
            switch |= (1<<(len(e)+1))|(1<<(len(e)+8))
            e+=[(X,Y),(Y,B)]+[(B,i) for i in (U,V,W)]+[(i,C) for i in (U,V,W)]+[(C,D),(D,0)]
            hi|=(1<<X)|(1<<Y)|(1<<B)
            lo|=(1<<X)|(1<<C)|(1<<D)
        n=4+8*m
        t,a,F0,_=run(n,e,lo)
        v,b,G0,_=run(n,e,hi)
        # 始终固定入口。在第二初态把 YB 和 CE 两线置负，从相对翻转恢复真实线值。
        t={z^switch for z in t};F0={z^switch for z in F0}
        assert F0==G0
        if m==1:
            seen=a&~((1<<6)|(1<<7))
            assert len({z&~seen for z in F0})==4
            groups=Counter(z&~seen for z in t)
            assert sorted(groups.values())==[2,2,2]
            assert len({z&seen for z in F0})==len(F0)
            E,D,_=verify(t,F0,seen,Counter())
            close(E,0)
            print('缺表数=G=2，隐藏无圈，组长',sorted([0]+list(groups.values())),'E=0')
        assert a==b and len(t)==2*3**m and len(F0)==len(G0)==len(v)==2*4**m
        assert lo.bit_count()==hi.bit_count() and {x>>len(e) for x in t}=={x>>len(e) for x in v}
        u,_,R,Q=diff(t,15)
        w,_,R2,Q2=diff(v,15)
        assert u==w and np.array_equal(R,R2) and np.array_equal(Q,Q2)
        print('只给可见菱形，两态各自相同，隐藏模块',m,'可达比例',F(len(t),len(F0)),1)
    # 可达集合并非全部静态表；检查只有单一终局缺失的推论。
    for r in range(3,8):
        B=1+r;n=B+r-1
        e=[(B,i) for i in range(1,B)]+[(i,0) for i in range(1,B)]+[(i,B) for i in range(B+1,n)]
        lamps=sum(1<<i for i in range(B+1,n))
        T,A,full,_=run(n,e,lamps)
        assert len(T)==len(full)-1==2**(r-1)-1
        for j in range(2,r+1):
            for t in range(r-j+1):
                S=((1<<(j+t))-1)|(((1<<j)-1)<<r)
                st=Counter()
                E,_,_=verify(T,full,S,st)
                close(E*2*len(T),one_hole(2**(j-1),2**max(r-j-t-1,0)))
    print('扇形缺一表，3–7 条两步支路，所有全可见/部分露出的支路数，OK')
if __name__=='__main__':
    rnd=Random(123923)
    examples()
    st=Counter()
    for n in range(1,6):
        pool=list(combinations(range(n),2))
        for mask in range(1<<len(pool)):
            e=[pool[i] for i in bitpos(mask)]
            if run(n,e,0) is None:continue
            st['连通图']+=1
            for b in range(1<<n):family(n,e,b,True,st,rnd)
    print('固定出口，1–5 点全部带编号简单连通图，所有起点及全部活动子区域',dict(st),flush=True)
    st=Counter()
    for n in (6,7,8):
        for _ in range(200):
            e=[(j,rnd.randrange(j)) for j in range(1,n)]
            extra=[(j,i) for i,j in combinations(range(n),2) if (j,i) not in e]
            e+=rnd.sample(extra,rnd.randint(1,min(6,len(extra))))
            family(n,e,rnd.randrange(1,1<<n),False,st,rnd)
    print('6–8 点伪随机实例，seed=123923，允许重复',dict(st))
    print('OK')
