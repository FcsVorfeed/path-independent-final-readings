"""热态与同权单圈。只需 NumPy。截断有解析误差界，浮点运算不作区间保证。"""
from math import sqrt,log,exp,ceil,erfc,comb
from statistics import NormalDist
from fractions import Fraction as F
from 接线与信息 import actual,ring,comparator,rows
import numpy as np
if not __debug__:raise RuntimeError("请勿启用 -O")
def norm1(h):return float(np.sum(abs(np.linalg.eigvalsh(h))))
def cdf(x):return .5*erfc(-x/sqrt(2))
def arrays(net,p):
    n,E,L,S=net
    T=actual(n,E,L)
    r=rows(T,S)
    U=sorted(r)
    a=1-2*p
    rho=np.array([[len(r[i]&r[j])*a**((i^j).bit_count())/len(T) for i in U] for j in U])
    sig=np.diag(rho.diagonal())
    V=np.array([[(-1)**((x&a).bit_count()) for a in U] for x in range(16)])/4
    X=lambda M:((V@M)*V).sum(axis=1)
    return rho,sig,X(rho),X(sig)
def two():
    for p in [0,.1,.21,.35,.5,.85,1]:
        r,s,y,x=arrays(comparator(),p)
        u,v,b,a=arrays(ring(2),p)
        t=(1-2*p)**4
        assert max(abs(y-b).max(),abs(x-a).max())<1e-13
        assert abs(norm1(r-s)-6*t/7)<1e-12 and abs(norm1(u-v)-6*t/7)<1e-12
        assert np.allclose(r@s,s@r)
        assert (abs(u@v-v@u).max()>1e-14)==bool(t)
        score=lambda A,B:.5+norm1(np.kron(A,A)-np.kron(B,B))/4
        pa,pb=score(r,s),score(u,v)
        # 甲的权重块分别为 6/7 和 1/7。两次有效读数对公平符号的总变差 t/2+t²/4。
        q=6/7
        assert abs(pa-(.5+2*q*(1-q)*t/4+q*q*(t/4+t*t/8)))<1e-12
        h=np.array([[4,3*t],[3*t,3]],float)/7
        d=np.diag(h.diagonal())
        assert abs(pb-score(h,d))<1e-12
        print('p =',p,'单份',.5+3*t/14,'甲二份',pa,'乙二份',pb)
        if p==0:
            vals,W=np.linalg.eigh(np.kron(h,h)-np.kron(d,d))
            print('乙两份差矩阵的谱',vals)
            print('正方向系数阵的行列式',np.linalg.det(W[:,-1].reshape(2,2)))
            assert abs(pa-41/49)<1e-14
            poly=lambda x:x**3-9*x**2-531*x-3159
            # 正根恰一个，以下只用有理数比较。
            assert poly((F('0.80729958615')*2-1)*49)<0<poly((F('0.80729958616')*2-1)*49)
def shift(r,d,K):
    # 单模热态，未移位时第 k 项为 (1-r)r^k。以下 D(d) 为实位移。
    b=(1-r)*d
    R=np.zeros((K,K))
    R[0,0]=(1-r)*exp(-b*d)
    j=np.sqrt(np.arange(K))
    R[0,1:]=R[0,0]*np.cumprod(b/j[1:])
    for i in range(K-1):
        R[i+1]=(b/j[i+1])*R[i]
        R[i+1,1:]+=(r/j[i+1])*j[1:]*R[i,:-1]
    assert abs(R-R.T).max()<1e-12
    return R
def score_gauss(h,m,tol=1.e-10,extra=0):
    r=3/(m+2); z=(1-r)/(1+r)
    d=h/(4*sqrt(z))
    # 比较位移 ±d。使用 r<1 时的数算符母函数和指数 Markov 界。
    t=(1+1/r)/2
    logE=log((1-r)/(1-r*t))+(1-r)*d*d*(t-1)/(1-r*t)
    K=max(12,ceil((logE-2*log(tol))/log(t)))+extra
    tail=exp((logE-K*log(t))/2)
    R=shift(r,d,K)
    # 两态之差只有奇偶交叉块。非零奇异值按正负各出现一次。
    prob=.5+float(np.linalg.svd(R[::2,1::2],compute_uv=False).sum())
    return prob,K,tail
def critical(m,target=2/3):
    y=2*NormalDist().inv_cdf(target)
    lo=0.;hi=y
    for i in range(39):
        h=(hi+lo)/2
        if score_gauss(h,m)[0]<target:lo=h
        else:hi=h
    sol=(lo+hi)/2
    p,K,t=score_gauss(sol,m)
    p2=score_gauss(sol,m,extra=48)[0]
    assert t<=1.001e-10 and abs(p2-p)<1e-11
    assert abs(p-target)<1e-10
    for h in (.25,y,1.5):
        prob=score_gauss(h,m)[0]
        assert cdf(h/2)<prob<.5+.5*sqrt(1-exp(-h*h/4))+1e-11
    return sol*sol,1-sol*sol/(y*y),score_gauss(y,m)[0],K,t,abs(p2-p)
def check_modes():
    # 逐项生成函数与另一算法对照。独立算法截断生成元后用 Hermitian 谱展开。
    for m in (2,4,8,31):
        r=3/(m+2)
        for d in (.05,.6):
            K=180
            a=np.diag(np.sqrt(np.arange(1,K)),1)
            e,V=np.linalg.eigh(1j*(a.T-a))
            U=(V*np.exp(-1j*d*e))@V.conj().T
            R=(U*((1-r)*r**np.arange(K)))@U.conj().T
            assert abs(R[:60,:60]-shift(r,d,60)).max()<1e-12
            r1=shift(r,d,60);r2=shift(r,-d,60)
            assert abs(norm1(r1-r2)/4-np.linalg.svd(r1[::2,1::2],compute_uv=False).sum())<1e-11
    print('8 组位移热态谱与生成函数对照通过')
if __name__=='__main__':
    two()
    check_modes()
    C=4*NormalDist().inv_cdf(2/3)**2
    floor=-4*log(8/9)
    print('2/3 小批常数、联合常数下界、最大节省比例',C,floor,1-floor/C)
    print('单四边圈 p=.4 渐近预测',C*5**8)
    print('m    联合常数    节省比例    小批恰达标时联合率    K    截断界    加48阶变化')
    for m in (2,3,4,5,7,10,20,50,100,1000,10000):
        rr=critical(m)
        print(m,*rr)
        if m==2:
            print('甲、乙每份、乙全局的未归一强噪声系数',C*7/6,C*49/36,rr[0]*49/36)
    print('OK')
