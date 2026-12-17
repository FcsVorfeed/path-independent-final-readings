"""未知实相位、任意复角度的两份公式，二次相位先验的复制矩，实符号高阶矩下界。
使用 NumPy、SymPy，所有试验均为理想矩阵运算。
"""
from itertools import product,combinations
from math import sqrt,comb
from fractions import Fraction as Q
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
if not __debug__: raise RuntimeError('请勿使用 -O')

def symmetric(V):
    F=np.eye(V*V).reshape(V,V,V,V).transpose(0,1,3,2).reshape(V*V,V*V)
    D=np.diag(np.eye(V).ravel())
    Phi=np.eye(V).ravel()/sqrt(V)
    SW=(np.eye(V*V)+F)/2
    real=SW-D+np.outer(Phi,Phi)
    assert np.allclose(real@real,real)
    return SW,real,F,D,Phi

def two():
    # 无噪声均匀矩形，截取一个实 Hadamard 矩阵。
    for V,H in [(8,5),(5,8),(8,16),(16,8)]:
        F=np.array([[(-1)**(i&j).bit_count() for j in range(H)] for i in range(V)])
        A=F@F.T/(V*H)
        mixed=np.eye(V)/V
        diff=np.kron(A,A)-np.kron(mixed,mixed)
        x,y,_,_,_=symmetric(V)
        real=.5+.5*(y*diff.T).sum()
        blind=.5+.5*(x*diff.T).sum()
        public=.5+.25*abs(np.linalg.eigvalsh(A-mixed)).sum()
        delta=max(0,1/H-1/V)
        assert abs(real-.5-(.25+.5/V)*delta)<1e-12
        assert abs(blind-.5-.25*delta)<1e-12
        print('V,H',V,H,'已知一份、未知角度两份、仅未知符号两份',np.round([public,blind,real],10))
    # 使用四次单位根作复相位平均，就能和连续均匀角度在二份上完全一致。
    for n in (2,3,4):
        H=2
        A=np.exp(1j*np.arange(n)[:,None]*np.arange(H)[None,:]*np.pi/5)
        rho=A@A.conj().T/(n*H); I=np.eye(n*n)/(n*n)
        tot=np.zeros_like(I,dtype=complex)
        for v in product([1,1j,-1,-1j],repeat=n):
            c=np.array(v)
            candidate=rho*np.outer(c,c.conj())
            tot+=np.kron(candidate,candidate)/4**n
        E=np.zeros_like(I)
        for i,j in combinations(range(n),2):
            E[i*n+j,j*n+i]=E[j*n+i,i*n+j]=abs(rho[i,j])**2
        assert np.allclose(tot-I,E)
    print('三组非均匀交叉相位，两份共同旋转后与交换块逐项相同。')

def bit(x,y):return (x&y).bit_count()&1

def matrices(a):
    V=1<<a
    for s in range(1,V):
        u=s&-s
        # 构造 s 正交补的一组基。每列在不同的非枢轴位取 1。
        columns=[b^(u if s&b else 0) for b in (1<<j for j in range(a)) if b!=u]
        M=np.array([[(-1)**sum(bit(x,v)*((h>>j)&1) for j,v in enumerate(columns))
                     for h in range(V//2)] for x in range(V)],dtype=np.int64)
        for t in range(V):
            if bit(s,t): continue
            P=np.zeros((V,V),dtype=np.int64)
            for x in range(V): P[x^s,x]=(-1)**bit(x,t)
            assert np.array_equal(P@P,np.eye(V)) and np.array_equal(P,P.T) and np.trace(P)==0
            for neg in (0,1):
                f=np.array([(-1)**(bit(u,x)*(bit(t,x)+neg)) for x in range(V)])
                F=M*f[:,None]
                assert np.array_equal(F@F.T,(V//2)*(np.eye(V,dtype=int)+(-1)**neg*P))
            yield P

def pauli():
    for a in range(2,6):
        V=2**a; H=V//2; N=V*(V-1)//2
        out=np.zeros((V*V,V*V),dtype=np.int32)
        ps=list(matrices(a))
        assert len(ps)==N
        for P in ps:
            ix=np.argmax(abs(P),axis=0);sign=P.sum(axis=0)
            row=(ix[:,None]*V+ix[None,:]).ravel()
            out[row,np.arange(V*V)]+=np.outer(sign,sign).ravel()
        _,_,F,D,Phi=symmetric(V)
        result=(F-D)+(np.outer(Phi,Phi)*V-D)
        assert np.allclose(out,H*result)
        print('a',a,'可实现的带符号方向',2*N,'两份平均差逐项准确。')
    # a=2，从六个无符号方向直接生成整数矩阵，独立的精确消元。
    ps=list(matrices(2)); V=4
    for k in (3,4):
        C=np.zeros((V**k,V**k),dtype=np.int64)
        for p in ps:
            for sign in (-1,1):
                block=np.eye(V,dtype=np.int64)+sign*p
                elt=np.array([[1]],dtype=np.int64)
                for i in range(k):elt=np.kron(elt,block)
                C+=elt
        assert not (C%2).any()
        C//=2
        assert np.trace(C)==6*V**k
        A=C-6*np.eye(V**k,dtype=np.int64)
        assert Q(int((A*A).sum()),36*V**k)==Q(2**(k-1)-1,6)
        rank=DomainMatrix.from_Matrix(sp.Matrix(A if k==3 else C)).rank()
        assert rank=={3:48,4:162}[k]
        print('精确消元 a=2，份数',k,'rank(C−6I)' if k==3 else 'rank C',rank)
    assert Q(48,64)*Q(3,6)<Q(4,9)
    assert 1-Q(162,512)>Q(2,3)
    print('a=2 门槛 k*=4，三份最多 %.11f；四份至少 %.11f'%(.5+.25*sqrt(.375),1-162/512))


def four_any():
    # 逐张检查 4 行 2 列的所有 256 张符号表。用有理多项式构造精确投影。
    def power(Z):
        T=np.kron(Z,Z)
        return np.kron(T,T)
    eye=np.eye(4,dtype=np.int64)
    C=sum(power(eye+sign*p) for p in matrices(2) for sign in (-1,1))//2
    I=sp.eye(256); M=sp.SparseMatrix(sp.Matrix(C))
    Qm=sp.SparseMatrix(I);q0=q4=1
    for lam in (8,12,16,24):
        Qm=Qm*(M-lam*I)
        q0*=-lam;q4*=4-lam
    for a,b in [(40,192),(40,352),(16,32)]:
        Qm=Qm*(M**2-a*M+b*I)
        q0*=b;q4*=16-4*a+b
    A=sp.Rational(1,q0);B=(sp.Rational(1,q4)-A)/4
    E=I-Qm*(A*I+B*M)
    assert E==E.T and E*E==E and E.trace()==134
    d=int(sp.ilcm(*[q.q for q in E.values()])) if hasattr(E,'values') else int(sp.ilcm(*[q.q for q in list(E)]))
    # E=P/d，P 的元素为整数。对象数组避免乘加溢出。
    P=np.array((d*E).tolist(),dtype=object)
    P=np.vectorize(int,otypes=[object])(P)
    val={}
    for bits in product([-1,1],repeat=8):
        Z=np.array(bits,dtype=np.int64).reshape(4,2)
        j=abs(int(Z[:,0]@Z[:,1]))
        r=Q(int((P*power(Z@Z.T)).sum()),d*8**4)
        val.setdefault(j,set()).add(r)
        assert (1+r-Q(134,256))/2>=Q(2,3)
    assert val=={0:{Q(89,96)},2:{Q(455,512)},4:{Q(1)}}
    print('所有 256 张表。Q(0),Q(4) 和投影分母',q0,q4,d)
    print('截去零空间和本征值 4 的方向，投影秩为 134。')
    for j in (0,2,4):
        r=next(iter(val[j]))
        print('列内积绝对值',j,'相干通过率',r,'最优率下界',(1+r-Q(134,256))/2)

def signs():
    # 行与列可整体翻号，利用此对称去掉首行首列，全部穷举。仅平均纯度不依赖其符号。
    for V,H in [(2,1),(3,2),(4,2),(5,2),(6,3),(8,3),(4,5)]:
        best=None
        for bits in product([-1,1],repeat=(V-1)*(H-1)):
            Z=np.ones((V,H),np.int64)
            Z[1:,1:]=np.array(bits).reshape(V-1,H-1)
            r=int(np.square(Z@Z.T).sum())
            if best is None or r<best:best=r
        delta=Q(best,(V*H)**2)-Q(1,V)
        assert delta>=max(Q(0),Q(1,H)-Q(1,V))
        print('V,H',V,H,'所有实符号的最小纯度增量',delta)
        if (V,H)==(5,2):assert delta==Q(8,25)>Q(3,10)
    # 小尺寸对完整独立符号平均三次张量幂，交叉复核 Y 高阶矩恒等式。
    for V,H,k in [(3,1,4),(4,2,3),(5,2,3)]:
        W=np.array(list(product([-1,1],repeat=V*H))).reshape(-1,V,H)
        R=W@W.transpose(0,2,1)/(V*H)
        avg=sum((np.kron(np.kron(r,r),r) if k==3 else np.kron(np.kron(r,r),np.kron(r,r))) for r in R)/len(R)
        overlap=V*R.reshape(len(W),-1)@R.reshape(len(W),-1).T
        assert abs(V**k*np.square(avg).sum()-(overlap**k).mean())<1e-11
        print('V,H,k',V,H,k,'符号矩阵平均态与重叠矩吻合，矩为',float((overlap**k).mean()))

if __name__=='__main__':
    two()
    pauli()
    four_any()
    signs()
    print('OK')