"""逐个二选一合并两步后，用纯态路径向量检查监测、盲演化和途中干涉检验。
每个掩码选在一个菱形两步完成时，读右支任一线足以标记当次的新奇偶。
"""
from math import sqrt
from itertools import product
import numpy as np
if not __debug__: raise RuntimeError('请勿使用 -O')

U=np.array([[1,-1j],[-1j,1]])/sqrt(2)
plus=np.array([1,1])/sqrt(2)

def put(x,j,val): return x^(1<<j) if (x>>j)&1 != val else x

def histories(n,r,b,phase=0):
    """每条历史由各次写出的新奇偶唯一标识。算每步实际合流振幅及最后记忆。"""
    assert r>=2 and 1<=b<=n*(r-1)
    L=r*n; S=2**L
    v=np.zeros((S,2**(n+b)),complex)
    for seq in range(S):
        x=m=0;amp=1
        for i in range(L):
            j=i%n;old=x>>j&1;y=seq>>i&1;branch=old^y
            if i<n:
                amp/=sqrt(2)
            else:
                z=(i-n)%b
                if i<n+b:
                    assert not m>>z&1
                    amp/=sqrt(2)
                else:
                    amp*=U[y,m>>z&1]
                m=put(m,z,old)
            # 先翻对应支路的上边，再翻同一支路的下边，故 x 变成写出的新奇偶。
            x=x^(branch<<j)
            assert x>>j&1==y
            if i==0 and y:amp*=np.exp(1j*phase)
            assert abs(abs(amp)**2-2**(-1-i))<1e-12
        v[seq,x*(1<<b)+m]=amp
    return v

def walsh(v):
    a=v.copy(); d=1
    while d<len(v):
        t=a.reshape(-1,2,d,a.shape[-1])
        p=t[:,0].copy();q=t[:,1].copy();t[:,0]=p+q;t[:,1]=p-q
        d*=2
    return a

def direct(n,r,b,mask=0):
    """第二种演化法，局部张量等距门直接连乘，不枚举历史。"""
    state=np.zeros((1<<(n+b),),complex);state[0]=1
    for i in range(n*r):
        j=i%n
        if i<n:
            active=[j]
            V=np.array([[1,1],[1,-1]])/sqrt(2)
        else:
            # 局部输入排列 x,m，输出 y,x。
            active=[j,n+((i-n)%b)]
            V=np.zeros((4,4),complex)
            for x,m,y in product(range(2),repeat=3):
                V[2*y+x,2*x+m]=(np.array([[1,1],[1,-1]])/sqrt(2) if i<n+b else U)[y,m]
            # 第一次用空记忆，补全其余列。后续用固定平坦幺正。
        assert np.allclose(V.conj().T@V,np.eye(len(V)))
        if mask>>i&1: V=V.copy();V[len(V)//2:,:]*=-1
        T=state.reshape([2]*(n+b))
        perm=active+[z for z in range(n+b) if z not in active]
        state=(V@T.transpose(perm).reshape(len(V),-1)).reshape(T.shape).transpose(np.argsort(perm)).reshape(-1)
        if not mask:
            expected=np.array([1],complex)
            for k in range(n+b):expected=np.kron(expected,plus if k<=i else [1,0])
            assert abs(abs(np.vdot(expected,state))-1)<1e-11
    # 变换为右位为 0 号的整数表示。
    return state.reshape([2]*(n+b)).transpose(list(range(n-1,-1,-1))+list(range(n+b-1,n-1,-1))).reshape(-1)

def half():
    # 局部路径文字是（上双位取值,下双位取值,记忆），中间只改上边一根。
    # 以单次重写嵌入为例，x 与 m 各一位，旧左右位置按当前遍数确定。
    for parity in (0,1):
        V=np.zeros((32,4),complex);W=np.zeros((8,32),complex)
        for x,m,y in product((0,1),repeat=3):
            old=(x<<1)|(parity^x)
            side=x^y
            upper=old^(1<<side)
            idx=((upper*4+old)*2+x)
            V[idx,2*x+m]=U[y,m]
            assert (old^upper).bit_count()==1
            W[upper*2+x,idx]=1
        assert np.allclose(V.conj().T@V,np.eye(4))
        assert np.allclose((W@V).conj().T@(W@V),np.eye(4))
        psi=V@np.kron(plus,plus)
        mem=psi.reshape(16,2).T@psi.reshape(16,2).conj()
        assert np.allclose(mem,np.eye(2)/2)
        psi=W@psi
        mem=psi.reshape(4,2).T@psi.reshape(4,2).conj()
        assert np.allclose(mem,.5*np.ones((2,2)))
    print('上边翻完后记忆为 I/2，整遍后恢复为 |+⟩。')

def check():
    assert np.allclose(U.conj().T@U,np.eye(2))
    half()
    for n,r in ((1,3),(2,2),(2,3),(3,3)):
        for b in range(1,n*(r-1)+1):
            v=histories(n,r,b)
            amp=v.sum(axis=0)
            assert np.allclose(abs(amp)**2,1/v.shape[1]) and np.allclose(amp,amp[0])
            w=np.linalg.norm(v,axis=1)**2
            assert np.allclose(w,1/len(v))
            c=w@w
            q=(abs(v@v.conj().T)**2).sum()
            assert abs(c-2**(-n*r))<1e-12 and abs(q-2**(-n-b))<1e-12
            marked=walsh(v)
            for seed in sorted({0,1,len(v)//3,len(v)-1}):
                assert np.allclose(marked[seed],direct(n,r,b,seed))
            assert np.allclose(np.linalg.norm(marked,axis=1),1)
            pair=marked.conj()@marked.T
            real=(pair.real**2).mean()
            imag=(pair.imag**2).mean()
            assert abs(real+imag-q)<1e-11
            print('菱形',n,'遍数',r,'记忆比特',b,'C,Q,继而实部和虚部平方平均',np.round([c,q,real,imag],10))
    for b in (1,2):
        actual=[]
        for phi in [0,np.pi/2,np.pi,1.5*np.pi]:
            a=histories(1,3,b,phi).sum(axis=0)
            w=(abs(a.reshape(2,-1))**2).sum(axis=1)
            assert abs(w[0]-(.5+.5*np.sin(phi) if b==1 else .5))<1e-11
            actual.append(float(w[0]))
        print('菱形 1 遍数 3 比特',b,'相位为 0,π/2,π,3π/2 的最终零概率',np.round(actual,9))
    for p in (.01,.15,.25,.4,.499):
        R=np.array([[sqrt(p),1j*sqrt(p)]])
        h=np.eye(2)-R.conj().T@R
        a,T=np.linalg.eigh(h)
        L=(T*np.sqrt(a))@T.conj().T
        assert np.allclose(L.conj().T@L+R.conj().T@R,np.eye(2))
        assert np.allclose(np.sum(abs(L)**2,axis=0),1-p)
        assert np.allclose(np.sum(abs(R)**2,axis=0),p)
        assert np.linalg.matrix_rank(L)==2
        # 累积前两遍的实振幅。
        dist=np.zeros(2)
        f=lambda x:sqrt(p if x else 1-p)
        for x in (0,1):
            u=np.array([f(z)*f(z^x) for z in (0,1)])
            dist[x]+=np.linalg.norm(L@u)**2
            dist[x^1]+=np.linalg.norm(R@u)**2
        assert np.allclose(dist,[(1+(1-2*p)**3)/2,(1-(1-2*p)**3)/2])
    print('偏置三遍的五组 3 维实现通过。')
    print('OK')
if __name__=='__main__':check()
