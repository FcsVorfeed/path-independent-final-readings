"""三个菱形、复角度任意未知。按字母计数分块的多份精确检验。
构造和报告均用整数或分数。候选先验采用四行配置的随机置换与共同的局部相位。
"""
from itertools import permutations,product
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from math import lcm
import sympy as sp
import numpy as np
if not __debug__:raise RuntimeError("请勿使用 -O")

# 高斯整数由一对有理整数表示。每对行的重叠是 1+i^d。
@lru_cache(None)
def value(z):
    a,b=1,0
    for t in z:
        if t==2:return 0,0
        if t==0:a,b=a*2,b*2
        elif t==1:a,b=a-b,a+b
        else:a,b=a+b,b-a
    return a,b

def group(k):
    types=defaultdict(list)
    for row in product(range(4),repeat=k):
        types[tuple(row.count(i) for i in range(4))].append(row)
    return types

def exponent(x,y,S):
    z=[0]*4
    for q in S:z[x[q]]+=1;z[y[q]]-=1
    return tuple(z)
def P(k):
    return [[j for j in range(k) if i>>j&1] for i in range(1<<k)]

@lru_cache(None)
def fourth_entry(xs):
    r=0;im=0
    for t in permutations(range(4)):
        a,b=value(tuple((t[u]-t[v])%4 for u,v in xs))
        r+=a;im+=b
    assert im==0
    k=len(xs)
    return Q(r,24*2**k)

def matrices(rows):
    b=sp.Matrix([[96*fourth_entry(tuple(sorted(zip(x,y)))) for y in rows] for x in rows])-96*sp.eye(len(rows))
    assert b==b.T
    return b

def eigen(M):
    return {int(k):int(v) for k,v in M.eigenvals().items() if k.is_Integer}

def project(A,R,test=lambda x:x>0):
    # 正交特征投影由精确的拉格朗日多项式给出。顺带核对谱完整和幂等。
    I=sp.eye(A.rows);E=sp.zeros(A.rows)
    assert sum(R.values())==A.rows
    for k in R:
        if test(k):
            P=I
            for v in R:
                if v!=k:P=P*(A-v*I)/(k-v)
            E+=P
    assert E==E.T and E*E==E
    return E


origin=(0,0,0,0)
def monomials(A,B):
    out=Counter()
    for p,a in A.items():
        for q,b in B.items():out[tuple(i+j for i,j in zip(p,q))]+=a*b
    return out
def expr(k,plain):
    U=Counter(tuple(int(i==j) for i in range(4)) for j in range(4))
    star=lambda A:Counter({tuple(-t for t in e):v for e,v in A.items()})
    V=Counter(tuple(2*t for t in m) for m in U)
    UU=monomials(U,star(U)); VV=monomials(V,star(V))
    R=monomials(monomials(U,U),star(V))
    c,a,b,d={2:(32,1,0,0),3:(224,16,0,0),4:(2992,76,5,-2),5:(27520,368,32,-10)}[k]
    if plain and k==5:c,a,b,d=25600,528,-8,-10
    out=Counter({origin:c})
    for M,mul in [(UU,a),(VV,b),(R,d),(star(R),d)]:
        for z,v in M.items():out[z]+=v*mul
    return out

def check(k,plain=False):
    power=P(k)
    totalRank=0
    posTr=0
    ch=Counter();witness=Counter()
    # 对相同的计数类型只求一次谱投影，再按字母置换还原所有有序坐标。
    cache={}
    for t,rows in group(k).items():
        tp=tuple(sorted(t))
        ch[tp]+=1
        if tp not in cache:
            base=group(k)[tp]
            B=matrices(base)
            vals=eigen(B)
            add=not plain and k==5 and tp==(0,1,2,2)
            E=project(B,vals,lambda x: x>0 or (add and x==0))
            common=int(lcm(*(int(x.q) for x in list(E))))
            L=np.array((common*E).tolist(),np.int64)
            assert common<=120 and np.max(abs(L))<=common and len(base)<=60
            assert np.array_equal(L@L,common*L)
            cache[tp]=(base,L,common,int(E.trace()),sum(v*c for v,c in vals.items() if v>0))
        base,L,common,rank,tr=cache[tp]
        totalRank+=rank;posTr+=tr
        labels=sorted(range(4),key=t.__getitem__)
        mapped=[tuple(labels[u] for u in x) for x in base]
        assert sorted(mapped)==rows
        add=Counter()
        for i,x in enumerate(mapped):
            for j,y in enumerate(mapped):
                if L[i,j]:
                    for S in power:
                        add[exponent(x,y,S)]+=int(L[j,i])
        for z,val in add.items():witness[z]+=Q(val,common)
    print('k',k,'秩',totalRank,'正谱和',posTr,'最优率的上界',Q(1,2)+Q(posTr,192*4**k))
    print('块（计数型、块数、阶、投影分母、块秩、正谱和）')
    for tp in sorted(cache):
        x,_,d,r,tr=cache[tp]
        print(''.join(map(str,tp)),ch[tp],len(x),d,r,tr)
    print('所有非零 Laurent 项共',sum(x!=0 for x in witness.values()),'，按指数的置换类型列出系数')
    print([(z,str(v)) for z,v in sorted(witness.items()) if z==tuple(sorted(z)) and v])
    if k in (2,3,4,5):
        assert witness==expr(k,plain)
        if plain:
            assert k==5 and totalRank==412 and posTr==37248
            p=Q(1,2)+(Q(25600-8*16,8**5)-Q(totalRank,4**5))/2
            assert p==Q(352,512)
            print("只取严格正谱时，最坏保证",p,"；添入 0122 零空间后提高 1/512。")
            return
        c={2:32,3:224,4:2992,5:27520}[k]
        value=Q(1,2)+(Q(c,8**k)-Q(totalRank,4**k))/2
        assert value==Q(1,2)+Q(posTr,192*4**k)
        print('上界和下界一致',value)
if __name__=='__main__':
    for k in (2,3,4,5):check(k)
    print('对照。五份但不加入 0122 零空间。')
    check(5,True)
    print('OK')