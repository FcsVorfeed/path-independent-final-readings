"""直接偏迹、对角化，与整数计数和逐线 X 分布交叉核对。需要 NumPy。"""
from collections import Counter,defaultdict
from itertools import combinations,product
from fractions import Fraction as F
from math import comb
from decimal import Decimal,localcontext
from random import Random
import numpy as np
from 割与回路 import run,geometry,subs,bits
if not __debug__:raise RuntimeError('请勿禁用断言')

def block(T,S,phase=None):
    U=sorted({w&S for w in T})
    H=sorted({w&~S for w in T})
    a=np.array([[0 if (u|h) not in T else (phase(u,h) if phase else 1)
                 for h in H] for u in U],complex)
    a=a/np.linalg.norm(a)
    A=a@a.conj().T
    return U,A,np.diag(A.diagonal())

def gap(A,B):
    return float(abs(np.linalg.eigvalsh(A-B)).sum()/2)

def xread(U,A,S):
    # 所有逐线 X 结果。x 的 1 表示负号。
    m=np.array([[(-1)**((x&u).bit_count()) for u in U] for x in subs(S)])
    vals=np.einsum('ki,ij,kj->k',m,A,m).real/len(m)
    assert abs(vals.sum()-1)<1e-11 and min(vals)>-1e-11
    return vals

def matchP(T,S,C,stats):
    N=len(T);G=len(C)
    U,A,B=block(T,S)
    d=gap(A,B)
    count={c:sum((w^c) in T for w in T) for c in C}
    h=Counter(t&~S for t in T)
    assert sum(count.values())==sum(j*j for j in h.values())
    L=1-1/G-d
    delta=1-sum(count.values())/(N*G)
    assert -1e-10<=L<=delta+1e-10 and delta<=(G-1)*L+1e-10
    if G>1 and delta>1e-9:
        if abs(L-delta)<1e-10:stats['误差上界取等']+=1
        if abs(L*(G-1)-delta)<1e-10:stats['误差下界取等']+=1
    if G==2:
        c=next(x for x in C if x)
        f=count[c]/N
        assert abs(d-f/2)<1e-11
        for p in (0,.1,.5,.8,1):
            noisy=A*np.array([[(1-2*p)**((a^b).bit_count()) for b in U] for a in U])
            assert abs(gap(noisy,B)-f*abs(1-2*p)**c.bit_count()/2)<1e-11
            stats['单圈含噪']+=1
    # 逐块重新构造整数非对角矩阵的未归一化权重。
    values=0
    rest=set(U)
    while rest:
        u=next(iter(rest));cl=sorted(rest.intersection({u^c for c in C}))
        rest.difference_update(cl)
        W=np.array([[0 if a==b else sum((a|z) in T and (b|z) in T for z in h)
                    for b in cl] for a in cl])
        values+=np.maximum(np.linalg.eigvalsh(W),0).sum()
    assert abs(values/N-d)<1e-10
    stats['区域']+=1

def split(a,b):
    # 0=D，1,2=U,V，3,4=P,Q，若干第4层中继与唯一的 H。
    top=5+a+b
    edges=[(3,1),(3,2),(4,1),(4,2),(1,0),(2,0)]
    for i in range(a+b):edges+=[(top,5+i),(5+i,3 if i<a else 4)]
    for lamps in (0,1,2):
        L=(1<<top)|[0,1+(1<<4),(1<<3)+(1<<4)][lamps]
        T=run(top+1,edges,L)
        N=[2*(a+b),4*a+2*b,4*(a+b)][lamps]
        J=[0,4*a,4*(a+b)][lamps]
        assert N==len(T) and J==sum(w^15 in T for w in T)
        U,A,B=block(T,15)
        assert abs(gap(A,B)-J/(2*N))<1e-11
        assert all(w>>len(edges)==1 for w in T)
    return F(1,2)+F(a,4*a+2*b)

def counterexample(left,right):
    # 0=D，1,2,3 是三条可见支路中继，4 是旁路中继，5 为 B，6 为旁路点。
    wires=[(5,j) for j in (1,2,3)]+[(j,0) for j in (1,2,3)]+[(6,4),(4,0)]
    top=7+sum(left)+sum(right)
    cur=7
    for v,(a,b) in enumerate([left,right],top):
        for i in range(a+b):
            wires+=[(v,cur),(cur,5 if i<a else 6)]
            cur+=1
    T=run(top+2,wires,3<<top)
    assert len(T)==22
    hidden=Counter(w&~63 for w in T)
    U,A,B=block(T,63)
    X=xread(U,A,63)
    R=len(hidden)
    rate=1-F(R,2*len(T))
    assert abs(2*float(rate)-1-gap(A,B))<1e-11
    cts=[sum(w^((1<<j|1<<k)*9) in T for w in T) for j,k in combinations(range(3),2)]
    assert cts==[16,16,16]
    print('三支路',left,right,'N',len(T),'各组大小及个数',dict(Counter(hidden.values())),
          '三种翻转成对数（有序）',cts,'最优率',rate,'X 最优率',.5+abs(X-1/64).sum()/4)
    return X

def family(m,s):
    # 选择一组，再选择组内一条支路。未使用的支路仍保留物理比特。
    H=1+m*s+m
    edges=[(p,1+i*s+j) for i,p in enumerate(range(1+m*s,H)) for j in range(s)]
    edges+=[(k+1,0) for k in range(m*s)]
    edges+=[(H,i) for i in range(1+m*s,H)]
    T=run(H+1,edges,1<<H)
    S=(1<<(2*m*s))-1
    U,A,B=block(T,S)
    assert len(T)==m*s and abs(gap(A,B)-1+1/s)<1e-11
    # 每条支路的两根 X 符号只通过乘积进入，均匀枚举这些乘积。
    ratios=[]
    for y in product([-1,1],repeat=m*s):
        a=sum(sum(y[i*s:(i+1)*s])**2 for i in range(m))/(m*s)
        ratios.append(a)
    assert abs(np.mean(ratios)-1)<1e-12
    assert abs(np.var(ratios)-2*(1-1/s)/m)<1e-12
    xopt=.5+np.mean(np.abs(np.array(ratios)-1))/4
    if m*s<=8:
        x=xread(U,A,S)
        assert abs(.5+abs(x-1/len(x)).sum()/4-xopt)<1e-11
    print('分组',m,s,'最优',1-1/(2*s),'逐线 X 最优',float(xopt))
    return xopt

def exactX(m,s):
    # 按每组负号数 j 分类。组的贡献是 (s-2j)^2。保留总和小于 ms 的所有项。
    # 因为似然比均值为 1，正负偏差之和相等。P_X = 1/2 + E[(1-L)_+]/2。
    h=Counter()
    for j in range(s+1):h[(s-2*j)**2]+=comb(s,j)
    a={0:1}
    for _ in range(m):
        t=defaultdict(int)
        for x,b in a.items():
            for y,c in h.items():
                if x+y<m*s:t[x+y]+=b*c
        a=t
    return F(1,2)+F(sum((m*s-x)*b for x,b in a.items()),2*m*s*2**(m*s))

def testphase():
    # 两个四边圈只共用 D。另加的相位只在两盏灯都选第二条支路时出现。
    w=[(5,1),(5,2),(1,0),(2,0),(6,3),(6,4),(3,0),(4,0)]
    T=run(7,w,(1<<5)|(1<<6))
    assert len(T)==4
    for a in (0,np.pi/3,np.pi/2,np.pi):
        U,A,B=block(T,15,lambda u,h: np.exp(1j*a) if u&2 and h&32 else 1)
        assert abs(gap(A,B)-abs(np.cos(a/2))/2)<1e-12
        print('相位差',a,'最优率',(1+gap(A,B))/2)

def main():
    for a,b in product(range(1,9),repeat=2):split(a,b)
    assert split(1,1)==F(2,3)
    print('64 组入口路径数，各 3 种灯位，出口相同。另复查 a=b=1。')
    x1=counterexample((2,2),(1,1));x2=counterexample((1,0),(1,6))
    assert np.max(abs(x1-x2))<1e-12
    print('64 种 X 串概率全部相同')
    for m,s in [(1,4),(2,3),(4,2),(4,4),(6,3)]:
        assert abs(float(exactX(m,s))-family(m,s))<1e-12
    rate=exactX(64,64)
    assert F(53490242771496,10**14)<rate<F(53490242771498,10**14)
    with localcontext() as ctx:
        ctx.prec=26
        print('分组 64 64，逐线 X 最优率（整数卷积）',Decimal(rate.numerator)/Decimal(rate.denominator),
              '联合最优率',F(127,128))
    testphase()
    st=Counter();rnd=Random(1436)
    for n in range(3,9):
        for _ in range(64):
            p=[(i,rnd.randrange(i)) for i in range(1,n)]
            d=[1]
            for i,j in p:d.append(d[j]+1)
            e=p+[(i,j) for i in range(n) for j in range(i)
                 if (i,j) not in p and d[i]==1+d[j] and rnd.random()<.6]
            if rnd.random()<.5:e.append(rnd.choice(e))
            T=run(n,e,rnd.randrange(1,1<<n))
            ref=next(iter(T));allc={0}
            for t in T:allc|={t^ref^x for x in allc}
            # 利用原稿第 66 页，所有差的线性张成就是活动图圈空间。
            A=0
            for c in allc:A|=c
            for S in sorted({A}|{A&rnd.getrandbits(len(e)) for _ in range(15)}):
                matchP(T,S,{c for c in allc if c&S==c},st)
    # 锐性，唯一缺口。B 有 d 个分叉，d-2 盏上游灯各自强制进入 B。
    for d in (3,4,5,6):
        edges=[(i,0) for i in range(1,d+1)]+[(d+1,i) for i in range(1,d+1)]
        edges+=[(d+2+j,d+1) for j in range(d-2)]
        T=run(2*d,edges,((1<<(d-2))-1)<<(d+2))
        G=2**(d-1)
        assert len(T)==G-1
        U,A,B=block(T,(1<<(2*d))-1)
        assert abs(gap(A,B)-(1-1/(G-1)))<1e-11
        print('锐性，圈秩',d-1,'可达表',len(T),'静态表',G)
    print(dict(st))
    print('OK')

if __name__=='__main__':main()
