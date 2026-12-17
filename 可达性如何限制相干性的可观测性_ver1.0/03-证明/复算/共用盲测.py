"""两轮共享、未知相位。戊 19–22。恒等式用有理函数和根式，
两套基变换以及还原为物理坐标后的投影用 NumPy 交叉检查。"""
from math import sqrt
import numpy as np
import sympy as sp
from network import serial, Network, branch_word
from fractions import Fraction as Q
from itertools import product

def formal_calc():
    # s,b 为 ±1，公共的 t,r 为实数
    t,r=sp.symbols('t r',real=True,positive=True)
    I=sp.I
    for b,s in product((1,-1),repeat=2):
        for A,B,C in [(b*t,I*s,b*r-I*s*t*r),(b,I*s*t,I*s*r-b*t*r)]:
            cross=sp.conjugate(A)*B+sp.conjugate(B)*C+sp.conjugate(C)*A
            assert sp.expand(cross-I*b*s*(t-r+t*t*r))==0
            assert sp.expand(sum(sp.conjugate(v)*v for v in (A,B,C))-(1+t*t)*(1+r*r))==0
    assert sp.simplify((t-r+t*t*r).subs(t,2*r/(1+sp.sqrt(1+4*r*r))))==0
    W=sp.Matrix([[t,I*s,-I*s*t*r,r] for s in (1,-1)]+[[1,I*s*t,I*s*r,-t*r] for s in (1,-1)]).T
    G=sp.diag(2,2,2*r*r,2*r*r)*(1+t*t)
    assert (W*W.H-G).applyfunc(sp.expand)==sp.zeros(4)
    d=sp.symbols('d',real=True)
    assert sp.simplify(2/(1+(3-d)/(1+d))-(1+d)/2)==0
    k=sp.symbols('k',real=True,positive=True)
    u=d/sp.sqrt(8*k);v=sp.sqrt(3)*(sp.Rational(1,3)-d)/sp.sqrt(128*k)
    U=sp.simplify((k*d*d*2)/(4*(2*k)**2))
    V=sp.simplify(k*((d-sp.Rational(1,3))**2+2*((3-d)/2-sp.Rational(4,3))**2)/(4*(4*k)**2))
    assert sp.simplify(u*u-U)==sp.simplify(v*v-V)==0
    B=4/sp.sqrt(3);C=1/(6*sp.sqrt(2*k))
    assert sp.simplify(u+B*v-C)==0
    L=sp.symbols('L',real=True)
    D=1-L+B**2*L
    val=C*C*L*(1-L)/D
    assert sp.simplify(L*U+(1-L)*V-val-D/B**2*(u-C*(1-L)/D)**2)==0
    assert sp.simplify((C/(1+B))**2-val-C**2*(1-(1+B)*L)**2/((1+B)**2*D))==0
    print('新增列的等幅性、外积和、两个平方距离、带权极值均通过符号恒等式。')

def F(k):
    a=np.arange(k)
    return np.exp(2j*np.pi*a[:,None]*a/k)/sqrt(k)

def make_table(d,k):
    assert 0<=d<=1/3 and k%2==0 and k>0
    f=F(3)
    plus=np.array([1,1])/np.sqrt(2)
    minus=plus*[1,-1]
    e=[np.kron(f[:,0],plus),np.kron(f[:,1],minus)]
    g=[np.kron(f[:,0],minus),np.kron(f[:,1],plus)]
    h1,h2=[np.kron(f[:,2],v) for v in (plus,minus)]
    r=sqrt((3-d)/(1+d));t=2*r/(1+sqrt(1+4*r*r))
    W=np.column_stack([t*g[0]+1j*s*g[1]-1j*s*t*r*h1+r*h2 for s in (1,-1)]
                     +[g[0]+1j*s*t*g[1]+1j*s*r*h1-t*r*h2 for s in (1,-1)])/sqrt((1+t*t)*(1+r*r))
    S=np.column_stack([sqrt((1+d)/2)*a+1j*s*sqrt((1-d)/2)*b for a,b in zip(e,g) for s in (1,-1)])
    return np.kron(S,F(k//2)),np.kron(W,F(k//2))

def check(X,Y,k):
    assert X.shape==Y.shape==(3*k,2*k)
    assert np.allclose(abs(X),1/sqrt(3*k)) and np.allclose(abs(Y),1/sqrt(3*k))
    old=X.T@X.conj()/(2*k)
    A=np.hstack([X,Y])
    full=A@A.conj().T/(4*k)
    # 两轮的最优判别率与两份交换判别率
    def probs(M):
        n=len(M)
        assert np.allclose(np.diag(M),1/n)
        off=M-np.eye(n)/n
        return (.5+abs(np.linalg.eigvalsh(off)).sum()/4, .5+np.trace(off@off).real/4)
    (p,a),(q,b)=probs(old),probs(full)
    assert (p+2*q)/3>=19/36-2e-13
    assert sqrt(max(0,a-.5))+4/sqrt(3)*sqrt(max(0,b-.5))>=1/(6*sqrt(2*k))-2e-12
    # 从线性映射求实际可测的两个投影，按 Born 概率计算两个方向。
    def kernel(Z):
        U,d,V=np.linalg.svd(Z,full_matrices=True)
        return V[np.count_nonzero(d>1e-9):].conj().T
    H=kernel(Y.conj().T)
    I,D,J=np.linalg.svd(X.conj().T@H,full_matrices=False)
    K=I[:,D>1e-9].conj()
    P=H@H.conj().T
    Q=K@K.conj().T
    p0=.5+np.trace(Q@(old-np.eye(2*k)/(2*k))).real/2
    q0=.5-np.trace(P@(full-np.eye(3*k)/(3*k))).real/2
    assert p0<=p+1e-12 and q0<=q+1e-12 and (p0+2*q0)/3>=19/36-1e-12
    return p,q,a,b

def cross_check():
    L=1/(1+4/sqrt(3));best=L/3
    rng=np.random.default_rng(19)
    for k in [2,4,6,8,10,14,16]:
        for d in list(np.linspace(0,1/3,21))+[best]:
            X,Y=make_table(d,k)
            p,q,a,b=check(X,Y,k)
            assert abs(p-(.5+d/4))<1e-12 and abs(q-(.5+(1/3-d)/8))<1e-12
            assert abs(a-(.5+d**2/(8*k)))<1e-12
            assert abs(b-(.5+3*(1/3-d)**2/(128*k)))<1e-12
        assert abs(a-b)<1e-12 and abs(a-(.5+L**2/(72*k)))<1e-12
        print('k =',k,'平衡点的两份交换胜率',f'{a:.12f}',f'{b:.12f}')
    for k in range(1,11):
        for j in range(20):
            A=np.exp(2j*np.pi*rng.random((3*k,4*k)))/sqrt(3*k)
            X,Y=A[:,:2*k],A[:,2*k:]
            if j==0:Y[:]=X
            if j==1:Y[:]=Y[:,[0]]
            if j==2:X[:]=X[:,[0]]
            if j==3:X[:]=Y[:]=1/sqrt(3*k)
            check(X,Y,k)
        z=(1+1j*sqrt(5))/sqrt(6)
        C=np.array([[z,z.conjugate(),1,1],[z.conjugate(),z,1,1],[1,1,-z,-z.conjugate()]])/sqrt(3)
        p,q,a,b=check(np.kron(C[:,:2],F(k)),np.kron(C[:,2:],F(k)),k)
        assert abs(a-b)<1e-12 and abs(a-(.5+1/(648*k)))<1e-12
    print('200 张任意或秩亏程序完成两项下界、共轭投影与实际 Born 得分检查。')
    v=np.ones(3)/sqrt(3)
    X=np.column_stack([v,1j*v])
    hat=X.T@X.conj()/2
    h=np.array([1,-1j])/sqrt(2)
    def rate(a):return .5+((a.conj().T@hat@a).real-.5)/2
    assert abs(rate(h.conj())-.75)<1e-14 and abs(rate(h)-.25)<1e-14
    print('共轭方向对照。bar b 与 b 的实际判别率',rate(h.conj()),rate(h))

def wiring(k):
    # 戊 12 的任意 k 构造。额外的乙区菱形只与原路线共用 D。
    prefix,parts,_=serial((3*k,2*k))
    n=prefix.n;u,l,r,h=n,n+1,n+2,n+3
    edges=prefix.wire+[(u,l),(l,prefix.drain),(u,r),(r,prefix.drain),(h,u)]
    assert n+4==5*k+7 and len(edges)==10*k+5
    diamond=[(len(edges)-5,len(edges)-4),(len(edges)-3,len(edges)-2)]
    old={}
    for num in (1,3):
        init=1 if num==1 else 1|(1<<u)|(1<<h)
        G=Network(n+4,edges,init,prefix.drain)
        _,out,_=G.expand()
        assert G.all_stops()==set(out) and G.time==(5 if num==1 else 12)
        w=2*k if num==1 else 4*k
        assert set(p for m,p in out.values())=={Q(1,3*k*w)}
        assert sum(m for m,p in out.values())==6*k*k*(1 if num==1 else 4)
        for t in out:
            a,b=[branch_word(t,j) for j in parts]
            c=branch_word(t,diamond)
            assert a.bit_count()==b.bit_count()==1 and c in (0,3)
            key=a.bit_length()-1,b.bit_length()-1+(2*k if c else 0)
            state=t&((1<<(len(edges)-1))-1)
            if num==1:old[key]=state
            if num==3 and key[1]<2*k:assert old[key]==state
        assert len(out)==3*k*w
    print('一般接线 k =',k,'点',n+4,'内线',len(edges),'支撑',6*k*k,'到',12*k*k)


def constants():
    # V≤3k，sqrt(V)≤(7/4)k；l=16384 k，代回两种失误概率。
    assert Q(7,4)**2>3
    noise=Q(4*162**2*9,16384**2)
    miss=Q(16*81**2*9,16384**2)+Q(1296,16384)+Q(144*7,4*16384)
    assert noise<Q(4,1000) and miss<Q(1,10)
    assert ((1-noise)+(1-miss)/2)/2>Q(2,3)
    assert 1-(2*noise+miss)/2>Q(2,3)
    # n≤k/32，n≥1，N=2n；k≥32。
    # 指数≤1/22。e^x≤1/(1−x)；e^{-9k}≤1/(1+9k)。
    expo=Q(64,16**2)/(6-Q(8,32))
    assert expo<=Q(1,22)
    R=1/(1-expo)/(1-Q(4,1+9*32))
    assert R-1<Q(4,9)
    print('严格常数。误报 ≤',noise,'好轮漏报 ≤',miss,'两队同时提供的 R 上界',R)


def moments():
    # 同一张公共 3×4 符号表的两种约化 Gram。归并相同的矩阵对计算精确混合矩。
    from collections import Counter
    joint=Counter()
    for signs in product((-1,1),repeat=12):
        Z=np.array(signs,dtype=np.int64).reshape(3,4)
        X=Z[:,:2]
        joint[tuple(map(int,(X.T@X).flat)),tuple(map(int,(Z@Z.T).flat))]+=1
    assert sum(joint.values())==4096 and len(joint)==130
    # 内积采用维数倍的归一化。第一轮为 2/6²，第二轮为 3/12²。
    n,m,s=0,0,0
    for (A,B),a in joint.items():
        for (C,D),b in joint.items():
            x=sum(i*j for i,j in zip(A,C))
            y=sum(i*j for i,j in zip(B,D))
            n+=a*b*x*x;m+=a*b*y*y;s+=a*b*x*x*y*y
    direct=Q(s,4096**2*18**2*48**2)
    sep=Q(n,4096**2*18**2)*Q(m,4096**2*48**2)
    assert direct==Q(1177,972) and sep==Q(65,54) and direct-sep==Q(7,972)
    print('4,096 张表的两两配对。混合矩',direct,'两矩之积',sep,'相差',direct-sep)

if __name__=='__main__':
    moments()
    constants()
    formal_calc()
    cross_check()
    for k in [1,2,3,4,6,9]:wiring(k)
    print('OK')