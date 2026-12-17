"""一般终局谱和五支路门槛。第一条路线只使用有理数和带余项的对数包络。
第二条路线逐个枚举物理掩码，按隐藏线串搭出环境的 Gram 矩阵并求本征值。
"""
from fractions import Fraction as Q
from math import comb, log2
from collections import defaultdict
from functools import lru_cache
from itertools import product
import numpy as np
if not __debug__: raise RuntimeError("请勿使用 -O")

def atanh2(y,n=26):
    """y∈[1,2]，用 2 atanh((y-1)/(y+1)) 的非负级数控制 ln y。"""
    assert 1<=y<=2 and isinstance(y,Q)
    t=(y-1)/(y+1)
    a=sum(2*t**(2*j+1)/(2*j+1) for j in range(n))
    b=a+2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return a,b

ln2=atanh2(Q(2))
@lru_cache(None)
def logs(x):
    """将任意正有理数缩到 [1,2] 后计算 log₂ 的上下界。"""
    assert x>0
    x=Q(x); d=0
    while x<1:x*=2;d-=1
    while x>=2:x/=2;d+=1
    a,b=atanh2(x)
    return (d+a/ln2[1], d+b/ln2[0])

def energy(probs):
    row=[(p,logs(p)) for p in probs if p]
    assert sum(probs)==1
    return (sum(-p*u for p,(l,u) in row),sum(-p*l for p,(l,u) in row))

def mult(a,k):
    assert k>=0
    return tuple(k*v for v in a)

def minus(a,b):
    return (a[0]-b[1],a[1]-b[0])

def plus(a,b):
    return (a[0]+b[0],a[1]+b[1])

def dist(k,p,mode):
    assert k>=1
    q=2*p*(1-p)
    if mode=='一灯':
        t=(1-2*q)**2
        return [(1+(k-1)*t)/k]+[(1-t)/k]*(k-1)
    assert mode=='奇表'
    return [q**j*(1-q)**(k-j)+(1-q)**j*q**(k-j)
            for j in range(k) for _ in range(comb(k-1,j))]

@lru_cache(None)
def costs(d,p,mode):
    out=[((Q(0),Q(0)),(Q(0),Q(0)))]
    for k in range(1,d+1):
        r=dist(k,p,mode)
        h=logs(len(r))
        w=Q(k,d) if mode=='一灯' else Q(1)
        out.append((mult(minus(h,energy(r)),w),mult(h,w)))
    return out

def bounds(d,p,a,mode):
    total=(Q(0),Q(0))
    for k,(c,h) in enumerate(costs(d,p,mode)):
        def prob(z):return comb(d,k)*z**k*(1-z)**(d-k)
        total=plus(total,minus(mult(c,prob(a*a)),mult(h,prob((1-a)**2))))
    return total

def enclose(x,n=16):
    a,b=x; s=10**n
    assert a<=b
    def show(j):
        return ('-' if j<0 else '')+str(abs(j)//s)+'.'+str(abs(j)%s).zfill(n)
    return '['+show((a*s)//1)+', '+show(-((-b*s)//1))+']'

def root(d,p,mode):
    lo=Q(0); hi=Q(1)
    for _ in range(50):
        m=(lo+hi)/2; i,j=bounds(d,p,m,mode)
        if i>0: hi=m
        elif j<0:lo=m
        else:raise ValueError("包络不足以判号")
    assert bounds(d,p,lo,mode)[1]<0 and bounds(d,p,hi,mode)[0]>0
    return lo,hi

def spectrum(tables,s,p):
    """每格计算 X 的一阶和二阶矩。所有表为 (物理字, 权重)。
    G_h 与其 Gram 矩阵有同一非零谱。模方联合律由本征向量读出。
    """
    hset=defaultdict(list); visible=defaultdict(float)
    for t,wt in tables:
        hset[t&~s].append((t&s,wt))
        visible[t&s]+=wt
    total=np.zeros(3)
    for block in hset.values():
        prob=np.array([val for v,val in block])
        pv=np.array([visible[v] for v,val in block])
        gram=np.array([[(1-2*p)**((v^w).bit_count()) for w,_ in block] for v,_ in block])
        gram=gram*np.sqrt(prob[:,None]*prob[None,:])
        e,V=np.linalg.eigh(gram)
        assert e.min()>-1e-11
        ok=e>1e-14
        joints=(V[:,ok]**2)*e[ok]
        assert np.max(abs(joints.sum(axis=1)-prob))<1e-11
        logs0=np.log2(e[ok][None,:])-np.log2(pv[:,None])
        total+=[joints.sum(),(joints*logs0).sum(),(joints*logs0**2).sum()]
    assert abs(total[0]-1)<1e-10
    return total[1:]

def brute(d,p,mode):
    letters=[y for y in range(2**d) if (y.bit_count()==1 if mode=='一灯' else y.bit_count()%2==1)]
    tables=[(sum(3<<(2*j) for j in range(d) if y>>j&1),1/len(letters)) for y in letters]
    weights=np.zeros((2*d+1,2))
    masks={}
    for s in range(2**(2*d)):
        moment=spectrum(tables,s,float(p))
        weights[s.bit_count()]+=moment
        masks[s]=moment[0]
    for s in masks:
        for j in range(2*d):
            assert masks[s|1<<j]>=masks[s]-2e-11
    def evaluate(a):
        dist_=[a**k*(1-a)**(2*d-k) for k in range(2*d+1)]
        x,y=np.array(dist_)@weights
        return x,y-x*x
    return evaluate

def check():
    d=5;p=Q(1,10);a=Q(63,100)
    for mode in ['一灯','奇表']:
        bracket=bounds(d,p,a,mode)
        corner=(Q(6297,10000),Q(1005,10000)) if mode=='一灯' else (Q(6303,10000),Q(995,10000))
        r0=bounds(d,corner[1],corner[0],mode)
        print(mode,'最不利角点 a,p',corner,'μ 包络',enclose(r0))
        assert r0[0]>Q(47,1000000) if mode=='一灯' else r0[1]<-Q(487,1000000)
        lo,hi=root(d,p,mode)
        mean,var=brute(d,p,mode)(float(a))
        assert float(bracket[0])-1e-11<mean<float(bracket[1])+1e-11
        assert (bracket[0]>0 and hi<a) if mode=='一灯' else (bracket[1]<0 and lo>a)
        print(mode,'a=0.63 处 μ 严格包络',enclose(bracket))
        print('门槛严格包络',enclose((lo,hi)))
        print('二分端点分数',lo,hi)
        print('全 1024 区域枚举，μ=%.14f，方差=%.14f'%(mean,var))
        f=brute(d,p,mode)
        r=float((lo+hi)/2)
        slope=(f(r+1e-6)[0]-f(r-1e-6)[0])/(2e-6)
        print('门槛处方差 %.12g，斜率 %.12g，斜率除标准差 %.12g'%(f(r)[1],slope,slope/f(r)[1]**.5))
        assert abs(f(r)[0])<2e-12
        for z in (0,.07,.2,.5,.58,.85,1):
            i,j=bounds(d,p,Q(str(z)),mode)
            assert float(i)-1e-11<f(z)[0]<float(j)+1e-11
        assert max(abs(x) for x in bounds(d,Q(0),Q(1,2),mode))<Q(1,10**21)
        assert all(j<=Q(1,10**21) for i,j in [bounds(d,Q(1,2),a,mode)])
        print('无噪声 μ(0.5) 与 0 一致，p=1/2 时 μ(0.63) 非正')
    print('OK')
if __name__=='__main__':check()