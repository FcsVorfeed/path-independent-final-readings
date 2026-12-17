"""验证真实接线、可见记录、最短差、SLD 与逐线 X 的信息。Python + NumPy。"""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations
from math import factorial, comb, sqrt
from random import Random
import numpy as np
if not __debug__:raise RuntimeError("请勿启用 -O")

def actual(n,edges,lamps):
    # 边的下标是线位，出口线排最后。D 固定编号 0。先按无向连通图重新算高度。
    assert len(set(tuple(sorted(e)) for e in edges))==len(edges)
    heights=[None]*n
    heights[0]=1
    for i in range(1,n):
        for a,b in edges:
            if heights[a]==i and heights[b] is None:heights[b]=i+1
            if heights[b]==i and heights[a] is None:heights[a]=i+1
    assert None not in heights
    changes=[[] for i in range(n)]
    changes[0].append((1<<len(edges),1))
    for i,(a,b) in enumerate(edges):
        if heights[a]<heights[b]:a,b=b,a
        if heights[a]>heights[b]:changes[a].append((1<<i,(1<<a)|(1<<b)))
    stack=[(0,sum(1<<v for v in lamps))]
    seen=set()
    T=set()
    while stack:
        t,bad=stack.pop()
        if (t,bad) in seen:continue
        seen.add((t,bad))
        if not bad:T.add(t)
        remaining=bad
        while remaining:
            v=(remaining&-remaining).bit_length()-1
            for bit,toggle in changes[v]:stack.append((t^bit,bad^toggle))
            remaining&=remaining-1
    return T

def rows(T,S):
    r=defaultdict(set)
    for t in T:r[t&S].add(t&~S)
    return r

def info(T,S):
    r=rows(T,S)
    N=len(T)
    G=[((a^b).bit_count(),a,b,len(r[a]&r[b])) for a,b in combinations(sorted(r),2) if r[a]&r[b]]
    if not G:return None
    g=min(e[0] for e in G)
    short=[(a,b,m) for k,a,b,m in G if k==g]
    q=Counter()
    total=F(0)
    imbalance=False
    for a,b,m in short:
        u,v=len(r[a]),len(r[b])
        imbalance|=u!=v
        q[a^b]+=F(2*m,N)
        total+=F(4*m*m,N*(u+v))
    Jx=sum(x*x for x in q.values())
    diff=F(0)
    for c in q:
        W=F(0)
        for a in r:
            b=a^c
            h=F(2*len(r[a]&r.get(b,set())),len(r[a])+len(r.get(b,set())))
            W+=F(len(r[a]),N)*h
            diff+=F(len(r[a]),N)*(h-q[c])**2
        assert W==q[c]
    assert total==Jx+diff and 0<Jx<=total<=sum(q.values())
    U=sorted(r)
    A=np.array([[len(r[a]&r[b])/N if (a^b).bit_count()==g else 0 for b in U] for a in U])
    s=np.array([len(r[a])/N for a in U])
    L=2*A/(s[:,None]+s[None,:])
    assert np.allclose((np.diag(s)@L+L@np.diag(s))/2,A,atol=1e-13)
    assert abs(np.trace(np.diag(s)@L@L)-float(total))<1e-12
    assert imbalance==bool(np.any(np.diag(s)@A != A@np.diag(s)))
    # 从实际矩阵的 X 基对角元求一阶 Fisher 信息，略去从未翻转的坐标。
    if S.bit_count()<=8:
        masks=[S]
        while masks[-1]:masks.append((masks[-1]-1)&S)
        V=np.array([[(-1)**((a&b).bit_count()) for a in U] for b in masks],float)/sqrt(len(masks))
        baseline=(V*V)@s
        deriv=((V@A)*V).sum(axis=1)
        assert abs(sum(deriv**2/baseline)-float(Jx))<1e-10
    return (g,q,total,Jx,imbalance)

def ring(m):
    # 顶层 m+1 盏灯，第 3 层 m 个峰，第 2 层 m 个谷，第 1 层 D。
    assert m>=2
    peaks=list(range(1+m,1+2*m))
    lamps=list(range(1+2*m,2+3*m))
    V=[(a,1+(j+k)%m) for j,a in enumerate(peaks) for k in (0,1)]
    E=V+[(j,0) for j in range(1,m+1)]+list(product(lamps,peaks))
    return 2+3*m,E,lamps,(1<<(2*m))-1

def comparator():
    # 两峰 P,Q。H 到 P 有三条私有两步路，到 Q 一条。初灯 H,Q,D。
    return 10,[(3,1),(3,2),(4,1),(4,2),(1,0),(2,0)]+[(9,i) for i in range(5,9)]+[(i,3 if i<8 else 4) for i in range(5,9)],[9,4,0],15

def family(m):
    # 把 m+1 个有编号的灯分给 m 个峰，r 个非空峰贡献 2^r 种可见串。
    n=m+1
    N=sum(comb(m,r)*2**r*sum((-1)**j*comb(r,j)*(r-j)**n for j in range(r+1)) for r in range(1,m+1))
    b=factorial(n)//2
    a=b+(m-1)*factorial(n)//6
    q=F(m*2**m*b,N)
    w=F(2*b,a+b)
    assert w==F(6,m+5) and q<=w
    return N,a,b,q,w

def words(m):
    # 独立枚举各个初灯的完整路径，直接异或最终各线。
    n,E,lamps,S=ring(m)
    ids={e:1<<j for j,e in enumerate(E)}
    choices=[[ids[l,a]^ids[a,b]^ids[b,0]^(1<<len(E)) for a,b in E[:2*m]] for l in lamps]
    T={0}
    for arr in choices:T={t^z for t in T for z in arr}
    return T

def blocks(T,S):
    r=rows(T,S)
    return Counter((max(len(r[a]),len(r[b])),min(len(r[a]),len(r[b])),len(r[a]&r[b]))
                   for a in r if (b:=a^S) in r and a<b and r[a]&r[b])

def check_pair(c):
    n,E,L,S=c
    T=actual(n,E,L)
    g,q,J,Jx,imb=info(T,S)
    assert g==4 and q=={15:F(6,7)}
    print('终局数',len(T),'块 (a,b,M) 及数量',dict(blocks(T,S)),'J =',J,'Jx =',Jx,'不等重',imb)
    return T

if __name__=='__main__':
    B=check_pair(comparator());T=check_pair(ring(2))
    assert info(B,15)[2:]==(F(6,7),F(36,49),False)
    assert info(T,15)[2:]==(F(36,49),F(36,49),True)
    for m in range(2,6):
        n,E,L,S=ring(m)
        T=words(m)
        if m<=3:assert actual(n,E,L)==T
        N,a,b,q,w=family(m)
        assert N==len(T)
        assert blocks(T,S)=={(a,b,b):m*2**(m-1)}
        if m<5:assert info(T,S)==(2*m,{S:q},q*w,q*q,True)
        print('m',m,'N',N,'a,b',a,b,'配对率',q,'J',q*w,'Jx',q*q)
    counts=Counter()
    rng=Random(132627)
    for n in range(4,9):
        for _ in range(140):
            E=[(i,rng.randrange(i)) for i in range(1,n)]
            E.extend((a,b) for a in range(1,n) for b in range(a) if (a,b) not in E and rng.random()<.26)
            T=actual(n,E,[v for v in range(n) if rng.random()<.52])
            for S in [(1<<len(E))-1,rng.getrandbits(len(E)),rng.getrandbits(len(E))]:
                test=info(T,S)
                if test is None:counts["无信号"]+=1;continue
                g,q,J,Jx,imb=test
                counts['有信号']+=1
                counts['不等重']+=int(imb)
                counts['X损失信息']+=int(J>Jx)
                counts['多条最短圈']+=int(len(q)>1)
    print('随机图和区域，种子 132627',dict(counts))
    print('OK')
