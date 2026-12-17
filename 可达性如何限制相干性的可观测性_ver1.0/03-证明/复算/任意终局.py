"""庚附录。任意表集、非均匀权重、由制备端任选公开相位时的一份判别界。
逐种子计算公开方案下的迹距离，再取程序平均。没有先把相位随机化再判别。
"""
from itertools import product
import numpy as np
if not __debug__:raise RuntimeError('请勿使用 -O')
from 末段 import support,rank

def field(n):
    # 小维度直接搜二元多项式。全部非零乘法均为单射，才接受。
    for poly in range((1<<n)|1,2<<n,2):
        def mul(x,y):
            u=0
            while y:
                if y&1:u^=x
                x<<=1
                if x>>n:x^=poly
                y>>=1
            return u
        if all(len({mul(a,b) for a in range(1<<n)})==1<<n for b in range(1,1<<n)):
            return poly,mul
    raise ArithmeticError(n)

def data(n):
    poly,mul=field(n)
    # b(x,y) = 乘积的最低位。枚举字典序最小的一组正交单位基。
    def basis(seq,choices):
        if len(seq)==n:return seq
        for i,x in enumerate(choices):
            b=basis(seq+[x],[y for y in choices[i+1:] if not mul(x,y)&1])
            if b:return b
    B=basis([],[x for x in range(1<<n) if mul(x,x)&1])
    assert len(B)==rank(B)==n
    assert [[mul(x,y)&1 for x in B] for y in B]==np.eye(n,dtype=int).tolist()
    return poly,B,[[mul(x,y)>>1 for x in B] for y in B]

def rawtags(n,T):
    # 矩阵中每格存一个二元向量。与种子点乘后得到该边的 CZ 指示。
    def f(t):
        r=0
        for i in support(t):
            for j in support(t):
                if i<j:r^=T[i][j]
        return r
    return [f(i) for i in range(1<<n)]
def signs(n,system):
    if system=='Hankel':
        d=2*n-3
        T=[[1<<(i+j-1) if i!=j else 0 for j in range(n)] for i in range(n)]
    else:
        d=n-1
        _,_,T=data(n)
    tags=rawtags(n,T)
    return np.array([[(-1)**((s&q).bit_count()) for q in tags] for s in range(1<<d)],dtype=float)
def all_pairs():
    total=0
    for n in range(1,9):
        poly,B,T=data(n)
        L=1<<n
        tags=rawtags(n,T)
        for a in range(1,L):
            for b in range(1,L):
                if a&b:continue
                total+=1
                c=tags[a]^tags[b]^tags[a^b]
                assert c!=0
                for x in (0,1,L//2,L-1):
                    assert c==tags[x]^tags[x^a]^tags[x^b]^tags[x^a^b]
        for j in range(n):
            # 一个可见位与任意隐藏串的相位比应给完整正交基。
            vals={tags[x]^tags[x^(1<<j)] for x in range(L) if not x>>j&1}
            assert len(vals)==L//2
        print(n,'位。模多项式',bin(poly),'正交基',B,'全体矩形所需随机位',n-1)
    print('不交非零差的有序对数',total)
    # 负对照。若按 |i-j| 共用一位，中心位对两边一起翻转的差全抵消。
    T=[[1<<abs(i-j) if i!=j else 0 for i in range(3)] for j in range(3)]
    tags=rawtags(3,T)
    assert tags[0]^tags[2]^tags[5]^tags[7]==0
    print('负对照。按距离分组在 3 位例子中没有消去四项乘积。')

def grid(n,mask,weights,states):
    # 直接以环境振幅的 SVD 得每 h 的正交列。对半正定 G_h 的非零谱也用 Gram 核查。
    seen=np.where(weights>0)[0]
    V=np.unique(seen&mask)
    H=np.unique(seen&~mask)
    ix=V[:,None]+H[None,:]
    P=weights[ix].sum(1)
    order=P.argsort(kind='stable')
    P=P[order];ix=ix[order,:]
    X=np.sqrt(weights[ix])[:,:,None]*states[ix]
    blocks=[];cols=[];labs=[]
    for i,h in enumerate(H):
        C=X[:,i,:]
        u,s,_=np.linalg.svd(C,full_matrices=False)
        r=sum(s>1e-12)
        E=u[:,:r]*s[:r]
        assert np.max(abs(E@E.conj().T-C@C.conj().T))<1e-12
        assert np.max(abs(E.conj().T@E-np.diag(s[:r]**2)))<1e-12
        blocks.append(E)
        cols.extend([i]*r);labs.extend(s[:r]**2)
    A=np.concatenate(blocks,axis=1)
    test=ix[:,cols]
    return P,np.array(labs),A,test,ix,X

def score(A):
    D=A@A.conj().transpose(0,2,1)
    idx=np.arange(D.shape[1])
    D[:,idx,idx]=0
    return np.abs(np.linalg.eigvalsh(D)).sum(1)/2,D

def check(n,mask,w,e,sg,rng):
    P,R,B,labels,ix,X=grid(n,mask,w,e)
    prob=abs(B)**2
    assert np.max(abs(prob.sum(0)-R))<1e-12 and np.max(abs(prob.sum(1)-P))<1e-12
    # 直接使用每张完整表自己的相位，每个程序都重新做一次偏迹。
    vals=np.vstack([sg,np.exp(2j*np.pi*rng.random((3,len(w))))])
    A=vals[:,labels]*B
    D,off=score(A)
    physical=(vals[:,ix,None]*X).reshape((len(vals),len(P),-1))
    assert np.max(abs(physical@physical.conj().transpose(0,2,1)-off-np.diag(P)))<1e-12
    m=len(sg)
    ratio=R[None,:]/P[:,None]
    err=0;nt=0
    for t in [1,1.5,3,8,32,128]:
        lower=prob[ratio>=t].sum()-1/t
        assert min(D)>=lower-1e-11
        g=(ratio<=1/t)
        bad=prob[~g].sum()
        Z=A[:m]*(~g)
        # 不把坏部分当成已归一化纯态。只丢掉其去对角项，代价至多该部分总迹。
        Dz,part=score(Z)
        assert max(Dz)<=bad+1e-12
        C=np.triu(A[:m]@(A[:m]*g).conj().transpose(0,2,1),1)
        rem=off[:m]-part-C-C.conj().transpose(0,2,1)
        err=max(err,float(abs(rem).max()))
        tn=np.linalg.svd(C,compute_uv=False).sum(1)
        assert max(D[:m]-Dz-tn)<1e-11
        cost=(abs(C)**2/P[None,None,:]).sum(axis=(1,2))
        assert max(tn**2-cost)<1e-11
        mass=(ratio*prob*g).sum()
        assert cost.mean()<=mass+1e-11 and mass<=1/t+1e-11
        assert D[:m].mean()<=bad+mass**.5+1e-11
        nt+=1
    return nt,err

def stress():
    rng=np.random.default_rng(17037)
    nt=0;err=0;nm=0
    for n in (2,3,4,5,6):
        L=1<<n
        for family in (['Hankel','最短'] if n<5 else ['最短']):
            sg=signs(n,family)
            for kind in range(5):
                w=rng.integers(0,12,size=L)
                if kind==0:w[:]=1
                if kind==2:w[::3]=0
                if kind==3:w=np.where(w<3,1,1000*w)
                if kind==4:w=(w>3).astype(int)
                assert w.sum()>0
                w=w/w.sum()
                if kind in (0,4):
                    E=np.ones((L,1))
                else:
                    E=rng.normal(size=(L,3))+1j*rng.normal(size=(L,3))
                    E/=np.linalg.norm(E,axis=1)[:,None]
                for mask in range(1<<n):
                    j,a=check(n,mask,w,E,sg,rng)
                    nt+=j;nm+=len(sg)+3;err=max(err,a)
    assert err<1e-11
    print('多种表集、非均匀权重和复环境，种子与掩码组合',nm,'阈值检查',nt)
    print('逐项三角分解最大误差',err)
    # 在有四个非零格子的例子里，只对每根物理线各自给一个随机号是无效的。
    # 可见 1 位，隐藏 1 位，完整同相 -> 可见纯态，迹距离总为 1/2。
    n=2
    sg=np.array([[(-1)**((s&t).bit_count()) for t in range(4)] for s in range(4)])
    P,R,B,index,_,_=grid(2,1,np.ones(4)/4,np.ones((4,1)))
    D,_=score(sg[:,index]*B)
    assert np.max(abs(D-.5))<1e-12
    print('负对照。逐位独立 Z 在 2 位同相方表上的迹距离一直为 1/2。')

if __name__=='__main__':
    all_pairs()
    stress()
    print('OK')
