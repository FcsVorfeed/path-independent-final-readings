"""直接对乙网的 n 份态分块，检查最优率是否趋近独立算出的位移热态极限。
Python + NumPy。以下为浮点复核而非区间证书。
"""
from math import comb,log,exp,sqrt
from statistics import NormalDist
import numpy as np
from 联合常数 import norm1,score_gauss
if not __debug__:raise RuntimeError("请勿使用 -O")

def decomp(a):
    ev,Q=np.linalg.eigh(a)
    assert ev[0]>0
    loga=(Q*np.log(ev))@Q.T
    return log(ev[-1]),log(ev[0]),loga
def batch(n,t):
    r=np.array([[4.,3*t],[3*t,3.]])/7
    s=np.diag(r.diagonal())
    la,lb,M=decomp(r)
    sa,sb,_=decomp(s)
    evidence=0.; skipped=0.;trA=trB=0.
    for j in range(n//2+1):
        k=n-2*j
        lm=log(comb(n,j)-(comb(n,j-1) if j else 0))
        # 块的迹为两个本征值按次数 k 组成的几何和乘行列式幂与重数。
        def mass(a,b):
            return exp(lm+(n-j)*a+j*b)*(-np.expm1((k+1)*(b-a)))/(-np.expm1(b-a))
        mr,ms=mass(la,lb),mass(sa,sb)
        trA+=mr;trB+=ms
        if mr+ms<1.e-17:
            skipped+=mr+ms
            continue
        i=np.arange(k+1)
        # 对称 k 次幂上，log r 的单体和为三对角矩阵，基矢按 1 的个数编号。
        off=M[0,1]*np.sqrt((i[1:])*(k-i[:-1]))
        B=np.diag((k-i)*M[0,0]+i*M[1,1])+np.diag(off,1)+np.diag(off,-1)
        w,Q=np.linalg.eigh(B)
        X=(Q*np.exp(lm+j*(la+lb)+w))@Q.T
        Y=np.diag(np.exp(lm+(n-j-i)*sa+(j+i)*sb))
        assert abs(np.trace(X)-mr)+abs(np.trace(Y)-ms)<2e-12
        evidence+=norm1(X-Y)
    assert max(abs(trA-1),abs(trB-1))<3e-12 and skipped<1e-13
    return .5+evidence/4

def check():
    for n in range(1,8):
        for t in (.2,.7,1.):
            R=np.array([[4.,3*t],[3*t,3.]])/7
            S=np.diag(R.diagonal())
            u=v=np.eye(1)
            for i in range(n):u=np.kron(u,R);v=np.kron(v,S)
            assert abs(batch(n,t)-(.5+norm1(u-v)/4))<1e-12
    print('1–7 份，3 种信号，21 组全张量与分块结果一致。')
    h=2*NormalDist().inv_cdf(2/3)
    ref=score_gauss(h,2)[0]
    print('归一信号固定为',h,'小批极限',2/3,'联合极限',ref)
    for n in (4,8,16,32,64,128,256,512,1024):
        t=h*7/(6*sqrt(n))
        joint=batch(n,t)
        print(n,'p',.5*(1-t**.25),'直接计算联合率',joint,'与极限差',joint-ref)
    assert abs(joint-ref)<1e-4
    print('OK')
if __name__=='__main__':check()
