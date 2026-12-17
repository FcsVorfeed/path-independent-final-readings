"""校准与检验。独立枚举相同静态清单的两种初态，并以有理数检查碰撞估计方差等式。"""
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
from math import prod,comb
from 可达表与误差 import run,bitpos
if not __debug__:raise RuntimeError("请勿使用 -O")

def collision_variance(row,s):
    n=sum(row);p=[F(d,n) for d in row]
    c=sum(x**2 for x in p);u=sum(x**3 for x in p)
    mid=var=F(0)
    for sample in product(range(len(p)),repeat=s):
        w=prod(p[t] for t in sample)
        j=F(sum(a==b for a,b in combinations(sample,2)),comb(s,2))
        mid+=w*j;var+=w*(j-c)**2
    assert mid==c and var==2*c*(1-c)/(s*(s-1))+4*(s-2)*(u-c*c)/(s*(s-1))
    a=F(n,max(row)*len(row))
    assert var/c**2<=F(2*len(row),s*(s-1))+F(4,s)*(1/a-1)
    return len(row)**s

def states():
    for r in range(3,8):
        # D=0；中继1..r；B=r+1；r−2 盏灯。分叉点上游的第一根线改接两新增节点。
        B=r+1
        lamps=sum(1<<(B+i) for i in range(1,r-1))
        Y,Z=B+r-1,B+r
        edges=[(B,i) for i in range(1,B)]+[(i,0) for i in range(1,B)]
        edges+=[(B+1,Y),(Y,Z),(Z,B)]+[(B+i,B) for i in range(2,r-1)]
        T,A,full,basis=run(Z+1,edges,lamps)
        U,AA,all2,_=run(Z+1,edges,lamps|(1<<Y)|(1<<Z))
        change=1<<(2*r+1)
        assert {x^change for x in U}==full and U==all2 and A==AA
        assert len(full)==len(T)+1==2**(r-1)
        print('r=',r,'相同静态集合',len(full),'与只缺一张的集合',len(T))

def cube(k):
    m=2**k;smallest=F(1);nsets=0;nequal=0
    for b in range(1,(1<<m)-1):
        t=list(bitpos(b));n=len(t);nsets+=1
        out=sum(1 for z in t for i in range(k) if not (b>>(z^(1<<i)))&1)
        assert out>=k
        if k<=3:
            # 直接算字符波幅，分母统一为 m*n，归一化后检查所有基圈同时为正和各单圈。
            raw=[sum((-1)**((x&y).bit_count()) for x in t)**2 for y in range(m)]
            assert sum(raw)==m*n and F(raw[0],m*n)==F(n,m)
            assert 2*sum(v*y.bit_count() for y,v in enumerate(raw))==out*m
        f=F(out,2*n*k)
        smallest=min(smallest,f)
        nequal+=f==F(1,2*(m-1))
    assert smallest==F(1,2*(m-1)) and nequal==m
    print('K=',k,'非空真子集数',nsets,'最小单圈随机检出率',smallest,'取等子集数',nequal)
if __name__=='__main__':
    states()
    print('方差恒等式逐序列检查',sum(collision_variance(row,s)
        for row in [(1,2),(1,2,1,0),(2,2,2,0),(1,1,1,1),(3,0,0,0)] for s in range(2,7)))
    for k in range(1,5):cube(k)
    print('OK')
