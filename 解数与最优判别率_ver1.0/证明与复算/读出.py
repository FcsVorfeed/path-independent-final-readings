"""只用整数和有理数。精确计算各种读出方式及两个相邻解数的实验分布。"""
from fractions import Fraction as Q
from math import comb,prod
from itertools import product
if not __debug__:raise RuntimeError('必须保留断言')

def optimal(pair,n):
    a,b=pair
    assert sum(a)==sum(b)==1
    return sum(max(prod(a[i] for i in seq),prod(b[i] for i in seq)) for seq in product(range(len(a)),repeat=n))/2

def rich(q,n):return 1-Q(1,2)*(1-q/2)**n

def weak(q,n):
    # 有圈读真实符号，无圈补公平符号，删除标记。加权概率同分母 2*(2v)^n。
    u,v=q.numerator,q.denominator
    if u==v:return rich(q,n)
    x=(v-u)**n;y=v**n
    num=0;c=1
    for j in range(n+1):
        num+=c*max(x,y)
        c=c*(n-j)//(j+1)
        if j<n:
            assert x%(v-u)==0
            x=x//(v-u)*(v+u)
    return Q(num,2*(2*v)**n)

def first(f,q):
    lo=0;hi=1
    while f(q,hi)<Q(2,3):lo,hi=hi,2*hi
    while hi-lo>1:
        m=(lo+hi)//2
        if f(q,m)<Q(2,3):lo=m
        else:hi=m
    a,b=f(q,lo),f(q,hi)
    assert a<Q(2,3)<=b
    return hi,round(float(a),12),round(float(b),12)

def test():
    tests=0
    for u in range(9):
        q=Q(u,8)
        raw=((1-q,q,Q(0)),(1-q,q/2,q/2))
        keep=((Q(1),Q(0)),(1-q/2,q/2))
        toss=(((1+q)/2,(1-q)/2),(Q(1,2),Q(1,2)))
        assert rich(q,2)-weak(q,2)==q*(1-q)/4
        for n in range(1,7):
            assert optimal(raw,n)==optimal(keep,n)==rich(q,n)
            assert optimal(toss,n)==weak(q,n)<=rich(q,n)
            tests+=1
    print('全读数、无圈恒正、无圈公平，枚举对照',tests)
    for denom in [2,4,8,16,32]:
        q=Q(1,denom)
        print('有圈率',q,'单份',rich(q,1),'首达 2/3 的份数与前后成功率显示值',first(rich,q),first(weak,q))
    # 无解与一解、B=32，等先验比较两种计数接口。
    def hits(q,n):return 1-(1-q)**n/2
    def wins(q,n):return weak(q/2,n)
    print('已知 B=32，区分 0 解与 1 解，计有圈',first(hits,Q(1,32)),'计胜负',first(wins,Q(1,32)))
    return tests

def witness():
    count=0
    for B,s in [(4,1),(4,2),(6,3),(8,4)]:
        p=[Q(1,B)]*s+[Q(B-s,B)]
        alt=[]
        for j in range(s):
            u=p.copy();u[j]=Q(0);u[-1]+=Q(1,B);alt.append(u)
        for n in range(1,6):
            chi=Q(0)
            for seq in product(range(s+1),repeat=n):
                d=prod(p[i] for i in seq)
                a=sum(prod(w[i] for i in seq) for w in alt)/s
                chi+=(a-d)**2/d
            r=1+Q(1,B*(B-s))
            assert chi==(1-Q(1,s))*r**n+Q(1,s)*(r+Q(1,B))**n-1
            count+=1
    print('删一个未知解，直接枚举全部观测串核对卡方量',count)
if __name__=='__main__':
    test();witness()
    print('OK')
