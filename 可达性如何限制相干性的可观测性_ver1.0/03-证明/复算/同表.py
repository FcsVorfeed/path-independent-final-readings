"""15 点和 23 点同一相位表。逐个终局核验两种初灯的共同部分。
矩阵元素用六次单位根表示，特征多项式的整数检验与浮点偏迹分别进行。
另查对一般非均匀例子、量子通道及扰动界。"""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
import numpy as np
import sympy as sp
from network import serial,branch_word

def reach(k,big=True):
    g,blocks,bridge=serial((2,3,3,3,4) if big else (2,3,4),2,k-1)
    assert (g.n,len(g.wire),g.time)==((23,32,{1:13,3:20}[k]) if big else (15,20,{1:9,3:16}[k]))
    times=9 if big else 1
    up=(Q(1),Q(3,4),Q(2,3),Q(1,4),Q(0))
    def law(s,opts):
        if len(opts)!=4:return [Q(1,len(opts))]*len(opts)
        assert opts==[a for a,b in blocks[-1]]
        j=sum(s>>a&1 for a in opts)
        return [(1-up[j])/j if s>>a&1 else up[j]/(4-j) for a in opts]
    stages,stops,D=g.expand(law)
    assert g.all_stops()==set(stops)
    hist=Counter()
    for s,seq,p in g.enumerate(law):
        assert len(seq)==g.time
        hist[s]+=p
    assert {s:q for s,(n,q) in stops.items()}==dict(hist)
    assert sum(n for n,q in stops.values())==6*times*4**k
    assert set(hist.values())=={Q(1,len(hist))}
    assert len(stops)==(24 if k==1 else 48)*times
    order=[1,2,4,8,14,13,11,7]
    table={}
    for s in stops:
        letters=[branch_word(s,block) for block in blocks]
        a,b,c,h,z=letters if big else [*letters[:2],1,1,letters[-1]]
        assert a in (1,2) and all(u in (1,2,4) for u in (b,c,h))
        i=6*(c.bit_length()-1)+2*(b.bit_length()-1)+(a-1)
        j=(3 if big else 1)*order.index(z)+h.bit_length()-1
        assert (i,j) not in table
        table[i,j]=s
    width=(4 if k==1 else 8)*(3 if big else 1)
    assert set(table)==set(product(range(18 if big else 6),range(width)))
    assert len({tuple(s>>i&1 for i in [*bridge,g.exit]) for s in stops})==1
    print(f'{k} 灯，{g.n} 点 {len(g.wire)} 内线。步数 {g.time}，历史 {sum(n for n,q in stops.values())}，可达 {len(stops)}，每张表 {next(iter(hist.values()))}，最多合流 {D}。')
    return {ij:s&~sum(1<<i for i in [*bridge,g.exit]) for ij,s in table.items()}

def constructs():
    U=np.empty((6,8),int)
    W=np.empty((6,8),int)
    for x in range(6):
        i,b=divmod(x,2)
        for y,(j,m) in enumerate([(0,0),(0,1),(1,0),(2,0)]):
            U[x,y]=2*i*j+3*b*m
        for y in range(4,8):
            j,m=divmod(y-4,2)
            U[x,y]=2*i*(1+j)+(-1)**(b+m)
        for y in range(8):
            j,m=divmod(y,2)
            W[x,y]=3*((i&j).bit_count()+b*m)
    def phase(nW):
        exponents=np.empty((18,24),int)
        for x,y in np.ndindex(exponents.shape):
            i,b=divmod(x,6)
            j,h=divmod(y,3)
            exponents[x,y]=2*i*h+(U if h<3-nW else W)[b,j]
        return exponents%6
    return phase

# 以 1,ζ 为基，ζ=e^{iπ/3}，ζ²=ζ-1。精确实根在此有理表示下重数翻倍。
zetapow=[sp.Matrix.eye(2)]
for _ in range(6):
    zetapow.append(zetapow[-1]*sp.Matrix([[0,-1],[1,1]]))
assert zetapow[6]==zetapow[0] and zetapow[3]==-zetapow[0]
def characteristic(e,expected):  # 求未除 18 的左框架算子的特征多项式
    d,q=e.shape
    assert len(expected)==d
    G=sp.zeros(2*d)
    for i,j in product(range(d),repeat=2):
        block=sum((int(v)*zetapow[t] for t,v in enumerate(np.bincount((e[i]-e[j])%6,minlength=6))),sp.zeros(2))
        G[2*i:2*i+2,2*j:2*j+2]=block
    x=sp.Symbol('x')
    assert G.charpoly(x).as_expr()==sp.expand(sp.prod((x-int(d*t))**2 for t in expected))
    assert all((d*t).denominator==1 for t in expected)
    assert sum(expected)==q and min(expected)>=0

def tracepos(X):
    return sum(np.maximum(np.linalg.eigvalsh(X),0))
def dist(X):
    return .5*sum(abs(np.linalg.eigvalsh(X)))
def gram(A):
    return A@A.conj().T
def off(A):
    return A-np.diag(np.diag(A))
def one_table():
    t1=reach(1); t3=reach(3)
    assert all(t1[k]==t3[k] for k in t1)
    phase=constructs()
    for nw in range(4):
        ex=phase(nw)
        rates=[]
        for q in (12,24):
            m=ex[:,:q]
            eig=(([Q(1)]*4+[Q(0)]*2)*(3-nw)+[Q(4,3),Q(2,3),Q(0)]*(2*nw) if q==12
                 else ([Q(1)]*2+[Q(3,2)]*4)*(3-nw)+[Q(4,3)]*(6*nw))
            characteristic(m,eig)
            D=lambda l:sum(max(Q(0),u/q-Q(1,l)) for u in eig)
            p=[(1+D(l))/2 for l in (18,q)]
            A=np.exp(1j*np.pi*m/3)/np.sqrt(18*q)
            for j,X in enumerate((A,A.T)):
                marginal=gram(X)
                assert np.allclose(np.diag(marginal),1/len(X))
                assert abs(.5+dist(off(marginal))/2-float(p[j]))<1e-12
            print('W 块数',nw,'乙侧维数',q,'甲乙最优率',*map(str,p),'未归一的左本征值', {str(k):v for k,v in Counter(eig).items()})
            rates.append(p[1 if q==12 else 0])
        x,y=rates
        assert 12*(2*x-1)+24*(2*y-1)==2
        assert max(x,y)>=Q(19,36)
        assert (x==y)==(nw==1)
        if nw==1:assert x==y==Q(19,36)
    print('六次单位根精确矩阵。两轮弱区中较高最优率的最小值 19/36。')

def small():
    t1=reach(1,False);t3=reach(3,False)
    assert all(t1[k]==t3[k] for k in t1)
    # 在有理函数域 Q(z) 做恒等式检验。|z|=1 时 1/z 就是共轭。
    z,x=sp.symbols('z x')
    C=sp.Matrix([[z,1/z,1,1],[1/z,z,1,1],[1,1,-z,-1/z]])
    c2=(z+1/z)**2/4
    for n,eigen in [(2,[0,(4-4*c2)/3,(2+4*c2)/3]),(4,[(4-4*c2)/3,(4+4*c2)/3,sp.Rational(4,3)])]:
        V=C[:,:n]
        G=V*V.subs(z,1/z).T/3
        assert sp.cancel(G.charpoly(x).as_expr()-sp.prod(x-v for v in eigen))==0
    print('三行相位表。有理函数恒等式核验通过。')
    for t in [Q(i,120) for i in range(31)]:
        u=np.sqrt(float(t))+1j*np.sqrt(float(1-t))
        B=np.kron(np.array([[u,u.conjugate(),1,1],[u.conjugate(),u,1,1],[1,1,-u,-u.conjugate()]]),[[1,1],[1,-1]])
        for n,f in [(4,[Q(2,3),Q(1,2)+(1-4*t)/12]),(8,[Q(1,2)+t/6,Q(5,8)])]:
            A=B[:,:n]/np.sqrt(6*n)
            for Y,p in zip((A,A.T),f):
                assert abs(.5+dist(off(gram(Y)))/2-float(p))<1e-12
            if t==Q(1,6):print('cos²θ = 1/6，乙侧维数',n,'甲乙最优率',*map(str,f))
    # 6×4 符号表在每行、列单独翻号后可固定第一行和第一列全正。
    # 检查全部余下的 2^15 种。解析证明独立于此浮点检验。
    A=np.ones((2**15,6,4),float)
    A[:,1:,1:]=(1-2*((np.arange(2**15)[:,None]>>np.arange(15))&1)).reshape((-1,5,3))
    s=np.linalg.eigvalsh(A.transpose(0,2,1)@A/6-np.eye(4))
    scores=.5+np.sum(abs(s),axis=1)/16
    assert abs(min(scores)-7/12)<1e-12
    # W 为 H4 去掉一行再与 H2 张量，后四列补到紧框架。
    F=np.array([[(-1)**(i&j).bit_count() for j in range(4)] for i in range(3)])
    W=np.kron(F,[[1,1],[1,-1]])
    assert np.array_equal(W@W.T,8*np.eye(6,dtype=int))
    assert abs(.5+dist(off(gram(W[:,:4].T/np.sqrt(24))))/2-7/12)<1e-12
    print('6×4 正负号穷举',len(scores),'组，第一轮最低 7/12，达界组数',int(np.count_nonzero(np.abs(scores-7/12)<1e-12)))
    print('若全部相位是单位根，达 19/36 需 6×4×(2×19/36−1) =',6*4*(2*Q(19,36)-1),'为代数整数，不可能。')

def more_tests():
    r=np.random.default_rng(360042)
    trials=0
    for V,h in [(3,2),(8,5),(16,8),(8,2),(12,7)]:
        for t in range(100):
            w=(1+.2*r.random((V,h))) if t%2 else np.ones((V,h))
            w/=w.sum()
            Z=np.sqrt(w)*np.exp(2j*np.pi*r.random((V,h)))
            L=gram(Z); S=gram(Z.T)
            dL=np.diag(np.diag(L));dS=np.diag(np.diag(S))
            a=max(np.diag(dL).real);b=min(np.diag(dS).real)
            assert b>a
            U,s,F=np.linalg.svd(Z,full_matrices=False)
            W=U@F.conj()
            assert np.allclose(W@S@W.conj().T,L)
            R=W.conj().T@dL@W
            T=(dS-R)/(1-np.trace(R))
            assert np.allclose(np.trace(T),1) and np.linalg.eigvalsh(T)[0]>-1e-12
            P=np.eye(V)-W@W.conj().T
            def channel(Y):
                return W.conj().T@Y@W+np.trace(P@Y)*T
            assert np.allclose(channel(L),S) and np.allclose(channel(dL),dS)
            assert dist(L-dL)-dist(S-dS)>=b-a-1e-12
            trials+=1
    print('局部模拟通道及严格间隔，复相位数值样本',trials)
    counter=np.sqrt([.98,.01,.01])[:,None]@np.sqrt([[.5,.5]])
    assert dist(off(gram(counter)))<.2 and abs(dist(off(gram(counter.T)))-.5)<1e-12
    for d in range(3,11):
        for m in range(1,d):
            for M in range(d+1,d+m+2):
                V=np.exp(2j*np.pi*r.random((d,M)))/np.sqrt(d)
                Z=V[:,:m]*np.exp(.05j*r.normal(size=(d,m)))
                S=gram(Z); U=gram(V[:,:m]);T=gram(V[:,m:])
                e=dist(S-U)
                left=dist(off(gram(Z.T)))+dist(off(gram(V)))+e
                assert left>=max(d-M+m,0)*(M/d-1)-1e-11
                assert e<=sum(np.sqrt(np.maximum(0,1-abs(np.diag(Z.conj().T@V[:,:m]))**2)))+1e-11
    print('两轮允许小幅重调，数值抽检通过。')

if __name__=='__main__':
    small()
    one_table()
    more_tests()
    print('OK')
