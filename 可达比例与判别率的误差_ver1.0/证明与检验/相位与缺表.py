"""谱、翻相噪声和有限计数核查。Python + NumPy。无需原稿工程。"""
from math import sqrt
from random import Random
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
import numpy as np
from 可达表与误差 import one_hole,close,tr,run
if not __debug__:raise RuntimeError('请勿使用 -O')

def rectangle():
    # 每一列为静态隐藏记录。完整 4×4 块有序枚举，包括不一定来自接线的子集。
    G=L=4
    st=Counter()
    for mask in range(1,1<<(G*L)):
        A=np.array([(mask>>i)&1 for i in range(16)],float).reshape(G,L)
        N=A.sum(); r=A.sum(axis=1); d=A.sum(axis=0)
        W=A@A.T-np.diag(r)
        D=tr(W)/N
        loss=1-1/G-D
        x=np.dot(d,d)/(G*N)
        assert -1e-12<=loss<=1-x+1e-12
        ev=np.linalg.eigvalsh(W)
        same=bool(np.all(W.sum(axis=1)==W.sum(axis=1)[0]) and ev[-2]<1e-10)
        assert same==(abs(loss-1+x)<1e-10)
        crit=False
        if np.all(d==d[0]):
            if d[0]==1:crit=True
            else:
                u=np.linalg.eigvalsh(A.T@A)
                crit=bool(np.all(r==N/G) and u[-2]<=N/G+1e-10)
        assert crit==(abs(loss-1+N/(G*L))<1e-10)
        st['非空表集']+=1
        if crit:st['原界取等']+=1
        if crit and 1<d[0]<G:st['中间组长取等']+=1
    print('4×4 抽象表格',dict(st))
    # 两张都行列平衡的矩阵，一张是两个分离的满块，另一张沿环连接。
    for A in [np.kron(np.eye(2),np.ones((2,2))),np.eye(4)+np.roll(np.eye(4),1,axis=1)]:
        W=A@A.T-np.diag(A.sum(axis=1))
        print('平衡例 N=8，D=',tr(W)/8,'W 谱',np.round(np.linalg.eigvalsh(W),8).tolist())

def gap_test():
    for k in (2,3,4,5,6,8,10):
        G=2**k;L=G;M=2*G*L;N=M-1
        E=one_hole(G,L)/(2*N)
        print('G=L=',G,'M=',M,'只缺一表，E=',format(E,'.11g'),
              '占旧上界比例',format(2*M*E,'.11g'),'隐藏打散前后误差倍数',format(E*2*N*G,'.11g'))
    for G in [2,4,8,16,32]:
        for L in [1,2,4,8,16,32,64]:
            A=np.ones((G,L));A[0,0]=0
            W=A@A.T-np.diag(A.sum(axis=1))
            val=(G*L-1)*(1-1/G)-tr(W)
            close(val,one_hole(G,L))
            assert 1/G-1e-10<=val<=1-1/G+1e-10

def char(k):
    G=2**k
    return np.array([[1-2*((u&v).bit_count()%2) for u in range(G)] for v in range(G)],float)

def channel(k,pi):
    G=2**k; B=char(k)
    M=B@np.diag(pi-1/G)@B.T
    D0=tr(M)/G;d=tr(M[1:,1:])/(G-1)
    close(D0,np.abs(pi-1/G).sum()/2)
    loss=D0-d
    assert -1e-12<=loss<=1/(2*(G-1))+1e-12
    ratio=G*(G-1)*loss
    assert ratio<=G/2*(1-G*min(pi))+3e-11
    if G<=8:
        eq=np.all(np.isclose(pi,0,atol=1e-12,rtol=0)|np.isclose(pi,2/G,atol=1e-12,rtol=0))
        assert eq==(abs(ratio-G/2)<1e-10)
    return ratio

def phases():
    rng=Random(174)
    st=Counter()
    for k in range(1,7):
        G=2**k
        for _ in range(200):
            v=np.array([rng.randrange(0,45) for _ in range(G)],float)
            if v.sum()==0:v[0]+=1
            channel(k,v/v.sum());st['随机相位分布']+=1
        # 只保留一个非零差。全体相位字符中选第一位为0的一半。
        pi=np.array([2/G if (i&1)==0 else 0 for i in range(G)])
        close(channel(k,pi),G/2)
        st['上界取等']+=1
    print('任意随机 Z，单缺表全可见',dict(st))
    # 地毯式检查小字母表中的任意概率，概率为 1/16 的倍数。
    def compositions(n,g):
        if g==1:yield (n,);return
        for i in range(n+1):
            for r in compositions(n-i,g-1):yield (i,)+r
    count=0
    for w in compositions(16,4):channel(2,np.array(w)/16);count+=1
    print('G=4，分母16上全部概率向量',count)
    for sel in combinations(range(8),4):
        pi=np.array([.25 if i in sel else 0 for i in range(8)])
        close(channel(3,pi),4.)
    print('G=8，均匀放在四个字符上的全部70种分布均取等')

def fan(k,d):
    # k+1 条下降路。前两条共用 d−2 根线，最后各走两步。先造真实导线，再异或。
    assert d>=2
    B=1; v=2;e=[]
    def link(u,w):
        bit=1<<len(e)
        e.append((u,w))
        return bit
    def extend(u,a):
        nonlocal v
        x=0
        for _ in range(a):
            x^=link(u,v);u=v;v+=1
        return u,x
    branch=[]
    stem,base=extend(B,d-2)
    for j in range(k+1):
        if j<2:u,x=extend(stem,1);x^=base
        else:u,x=extend(B,d-1)
        branch.append(x^link(u,0))
    extra=0
    lamps=0
    for _ in range(k-1):
        lamps|=1<<v;extra^=link(v,B);v+=1
    assert len(set(e))==len(e) and len(set(branch))==k+1
    F0=set()
    for mask in range(1<<(k+1)):
        if mask.bit_count()%2!=(k-1)%2:continue
        t=extra^(((k-1)%2)<<len(e))
        for j,x in enumerate(branch):
            if mask>>j&1:t^=x
        F0.add(t)
        if mask==(1<<(k+1))-1:drop=t
    if k<=4 and d<10:
        actual,_,full,_=run(v,e,lamps)
        assert actual==F0-{drop} and full==F0
    return [drop]+sorted(F0-{drop})

def iid():
    for k in range(2,5):
        for d in (2,3,6,9):fan(k,d)
    print('12 张共享前缀网络与逐步合法动作枚举一致')
    for k in (2,3,4,5,6,7,8):
        G=2**k;d=12*k
        rows=fan(k,d)
        dist=np.array([[(u^v).bit_count() for v in rows] for u in rows])
        assert sum(dist[0]==4)==1 and sum(dist[0]<2*d)==2
        for p in (0.,.01,.1,.23,.5,.66,.95,1.):
            z=abs(1-2*p)
            W=z**dist-np.eye(G)
            P0=.5+tr(W)/(2*G);P=.5+tr(W[1:,1:])/(2*(G-1))
            E=P0-P
            assert E>=-2e-12 and E<=1/(4*(G-1))+2e-12
            assert abs(E-z**4/(4*(G-1)))<=(G-2)*z**(2*d)/2+3e-12
            if p==0.:close(E,1/(2*G*(G-1)))
            if p==.1:
                bound=G*(G-1)*(G-2)*F(4,5)**(2*d)
                print('p=1/10, k=',k,'d=',d,'P静态=%.12f P可达=%.12f'%(P0,P),
                      '放大倍数=%.9f'%(E*2*G*(G-1)),'主项误差界 < %.3g'%(float(bound)*1.01))
    # 固定 k=6,d=72 的严格界用有理数，不依赖浮点对角化。
    G=64
    err=G*(G-1)*(G-2)*F(4,5)**144
    assert err<F(1,10**8)
    print('G=64，误差倍数主项',F(G,2)*F(4,5)**4,'偏离 < 1e-8 已用有理数检查')

if __name__=='__main__':
    gap_test()
    phases()
    iid()
    rectangle()
    print('OK')
