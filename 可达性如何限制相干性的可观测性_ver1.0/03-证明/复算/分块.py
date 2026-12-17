"""丙附录的一般字母情形。用未归一化环境概率矩阵复核截取后的四符号平均和分组测试。
每个字母由一个可见位和一个隐藏位组成。允许缺表。"""
from itertools import product
import numpy as np
from math import sqrt,prod
if not __debug__:raise RuntimeError('请勿使用 -O')

def spectra(w,p):
    w=np.array(w,float);w=w/w.sum()
    assert w.shape==(2,2)
    # 环境的两个列向量。每个隐藏位各自选本征基。
    E=np.array([[sqrt(1-p),sqrt(1-p)],[sqrt(p),-sqrt(p)]])
    blocks=[];h=[];R=[]
    for y in (0,1):
        A=E*np.sqrt(w[None,:,y])
        r,U=np.linalg.eigh(A@A.T)
        keep=r>1e-13
        B=A.T@U[:,keep]
        assert np.allclose(B.T@B,np.diag(r[keep]))
        h+=[y]*sum(keep);R+=list(r[keep]);blocks.append(B)
    B=np.hstack(blocks);P=w.sum(1)
    assert np.allclose((B**2).sum(1),P) and np.allclose((B**2).sum(0),R)
    return B,P,np.array(R),np.array(h)

def copies(B,n):
    a=B
    for _ in range(1,n):a=np.kron(a,B)
    return a

def combi(a,n):
    return np.array(list(product(a,repeat=n)))

def case(w,p):
    B,P,R,h=spectra(w,p)
    assert np.min(P)>0
    pv=copies(P,2);T=copies(B,2)
    v=combi([0,1],2); hv=combi(h,2)
    v0=2*v[:,None,0]+hv[None,:,0]
    v1=2*v[:,None,1]+hv[None,:,1]
    rng=np.random.default_rng(314159)
    # f,g 可以依赖 v,u，不可依赖随机符号。检验平方和恒等式，不用最后概率上界。
    f=rng.uniform(0,1,T.shape)*np.exp(2j*np.pi*rng.random(T.shape))
    g=(rng.random(T.shape)<.68).astype(complex)
    K=np.ones((4,4))-np.eye(4)
    key=hv[:,0]*2+hv[:,1]
    brute=0.
    for seed in range(0,65536,512):
        # 各位置局部 r 各 4 位，前段 α、后段 β 各 4 位。其余参数根本不影响相位。
        t=np.arange(seed,seed+512)[:,None,None]
        r=((t>>v0)^(t>>(4+v1))^((t>>(8+v0))&(t>>(12+v1))))&1
        Z=1-2*r
        V=T[None,:,:]*Z
        M=(V*f)@((V*g).transpose(0,2,1).conj())
        brute+=(np.abs(M)**2*K[None,:,:]/pv[None,None,:]).sum()
    brute/=65536
    exp=0j
    for i,j in product(range(4),repeat=2):
        if i==j:continue
        mask=i^j
        row=T[i]*T[j]*f[i]*g[j].conj()
        D=np.array([row[key==k].sum() for k in range(4)])
        for k,l in product(range(4),repeat=2):
            if mask&(k^l):continue
            exp+=D[k]*D[l].conj()*(1 if k==l else .5)/pv[j]
    assert abs(brute-exp)<1e-11
    print('单段权重',w,'p',p,'65536 次种子与空隙展开的加权平方和 %.12g 最大差 %.4g'%(brute,abs(brute-exp)))

def span(C):
    if C.size==0:return np.zeros((C.shape[0],0),complex)
    u,s,_=np.linalg.svd(C,full_matrices=False)
    return u[:,s>1e-10]

def lower():
    rng=np.random.default_rng(384655)
    n=4; checks=0;pos=0;unions=0
    v=combi([0,1],n)
    for w in ([[1,1],[1,1]],[[1,4],[2,0]],[[8,2],[3,4]],[[1,0],[2,4]]):
        for p in (0,.04,.22):
            B,P,R,h=spectra(w,p)
            A0=copies(B,n);pv=copies(P,n)
            H=combi(h,n);rs=combi(R,n)
            label=2*v[:,None,:]+H[None,:,:]
            X=np.log2(rs[None,:,:]/P[v][:,None,:])
            for b in range(3):
                # 允许单字母任意额外相位。β 与 α 各用 b 位，构造确实满足切割秩。
                phi=np.zeros_like(A0,dtype=complex)
                memory=np.zeros((*A0.shape,b),dtype=int)
                for i in range(n):
                    alpha,beta=rng.integers(0,2,size=(2,4,b))
                    z=label[:,:,i]
                    phi+=np.exp(1j*rng.uniform(-3,3,size=4))[z].imag+np.pi*(beta[z]*memory).sum(2)
                    memory+=alpha[z]
                A=A0*np.exp(1j*phi)
                rho=A@A.conj().T
                D=abs(np.linalg.eigvalsh(rho-np.diag(pv))).sum()/2
                for gamma in (.13,.55,1.25):
                    events=[];tests=[]
                    for i in range(n):
                        for j in range(i+1,n+1):
                            length=j-i; dim=2**length
                            event=X[:,:,i:j].sum(2)-b*((i>0)+(j<n))>=gamma
                            prob=(A0[event]**2).sum()
                            right=2**(n-j);left=2**i
                            # 对完整 A 的每一列，按区间外坐标切片，再按事件截取、拼接、取张成。
                            vals=(A*event).reshape(left,dim,right,-1).transpose(1,0,2,3).reshape(dim,-1)
                            W=span(vals)
                            Pj=W@W.conj().T
                            T=np.kron(np.eye(left),np.kron(Pj,np.eye(right)))
                            assert np.trace(T@rho).real>=prob-1e-9
                            assert T.diagonal().real@pv<=2**(-gamma)+1e-9
                            assert D>=prob-2**(-gamma)-1e-9
                            events.append(event);tests.append(T)
                            checks+=1;pos+=prob>0
                    # 格长 1，在等 P 的组内作投影。非均匀二值时退化为单点组。
                    if P[0]==P[1]:
                        W=span(np.concatenate(tests,axis=1))
                        M=W@W.conj().T
                    else:
                        M=np.diag(np.sum(tests,axis=0).diagonal().real>1e-10)
                    union=np.any(np.stack(events),axis=0)
                    prob=(A0[union]**2).sum()
                    assert np.trace(M@rho).real>=prob-1e-9
                    unions+=1
    print('四段区间支撑',checks,'有正概率事件',int(pos),'格并集通过率检验',unions)

if __name__=='__main__':
    for w,p in [([[1,1],[1,1]],0),([[1,2],[3,0]],.07),([[2,3],[1,4]],.28),([[2,3],[4,1]],0)]:
        case(w,p)
    lower()
    print('OK')
