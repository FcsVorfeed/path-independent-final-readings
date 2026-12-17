"""庚附录。按真实物理位直接偏迹、两种支撑同一区域对照、两门槛与有限长度。
涉及概率下界的计算只使用整数与有理数。无须抽样或构建大型量子态。
"""
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb,factorial,atan,pi,sqrt
from collections import Counter,defaultdict
from 末段 import rank,mix,support,raw_terms,words
from 临界值 import logs,energy,mult,minus,plus,enclose
if not __debug__:raise RuntimeError('请勿使用 -O')

def ceiling(a,b):return -((-a)//b)

def bounds_walk(r,pre=112,last=2048,stop=5200):
    # X=±1 各占 1/16，其余 0。q[j] = p[j]/p[0]。
    # p[j+1]/p[j] 逐层反向递推，每一步双向舍入。
    T=1<<pre
    J=min(r,last)
    K=min(r,stop)
    assert K>=J
    l=0;u=0 if K==r else T
    poles=[]
    for j in range(K,0,-1):
        c=(r-j+1)*T*T
        l,u=c//(14*j*T+(r+j+1)*u),min(T,ceiling(c,14*j*T+(r+j+1)*l))
        assert 0<=l<=u<=T
        if j<=J:poles.append((l,u))
    low=[T];high=[T]
    for x,y in reversed(poles):
        low.append(low[-1]*x//T)
        high.append(ceiling(high[-1]*y,T))
    # 余下各项至多 q[J]，由对称单峰性。
    return low,high,T

def bounds_b(d,pre=112,last=2048):
    # V 服从 Bin(2d,1/2)-d。
    T=1<<pre
    low=[T];high=[T]
    for j in range(1,min(d,last)+1):
        low.append(low[-1]*(d-j+1)//(d+j))
        high.append(ceiling(high[-1]*(d-j+1),d+j))
    return low,high,T

def total_hi(array,count):
    return 2*(sum(array)+(count+1-len(array))*array[-1])-array[0]

def event(r,d,tx,ty,pre=112,last=2048,stop=5200):
    # 计算 U≥tx 且 V≤−ty−U，或用对称性翻转两个不等式。
    assert tx>=1 and ty>=1
    u,up,n=bounds_walk(r,pre,last,stop)
    v,vp,m=bounds_b(d,pre,last)
    assert n==m
    bot=total_hi(up,r)*total_hi(vp,d)
    w=sum(v[tx+ty:])
    good=0
    for j in range(tx,min(len(u),len(v)-ty)):
        good+=u[j]*w
        w-=v[j+ty]
    return Q(good,bot)

def check_bounds():
    for r in range(1,29):
        a={0:1}
        for _ in range(r):
            b=Counter()
            for i,t in a.items():
                b[i+1]+=t;b[i-1]+=t;b[i]+=14*t
            a=b
        l,h,T=bounds_walk(r,pre=32,last=13,stop=19)
        assert all(x*a[0]<=T*a[i]<=y*a[0] for i,(x,y) in enumerate(zip(l,h)))
        assert total_hi(h,r)*a[0]>=16**r*T
        d=r+2
        b=[comb(2*d,j+d) for j in range(d+1)]
        l,h,T=bounds_b(d,pre=32,last=11)
        assert all(x*b[0]<=T*b[i]<=y*b[0] for i,(x,y) in enumerate(zip(l,h)))
        assert total_hi(h,d)*b[0]>=4**d*T
        for tx,ty in [(1,1),(3,5),(5,2)]:
            y=event(r,d,tx,ty,pre=40,last=17,stop=19)
            x=Q(sum(a[i]*sum(b[i+ty:]) for i in range(tx,r+1)),16**r*4**d)
            assert y<=x
    print('小规模逐步卷积、二项系数、故意截短的单峰尾界和双向舍入通过')

def fixed():
    d=65536;r=4*d;k=32
    p1=event(r,d,29,33)
    p2=event(r,d,64,14)
    print('无噪声，d =',d,'两种相反的区域类型概率下界（还未扣除坏秩）',enclose((p1,p1),12),enclose((p2,p2),12))
    loss=Q(1,2**12)
    assert p1-loss>Q(7586,10**5) and p2-loss>Q(5927,10**5) and p1+p2-loss>Q(13537,10**5)
    print('以 2^(-20) 为程序例外比例上界。两个方向扣除秩损失后的区域概率下界')
    for x in [p1,p2,p1+p2]:
        print(enclose((x-loss,x-loss),12))
    assert Q(1,2**k)/loss==Q(1,2**20)
    assert 2**(16-29-1)==1/2**14 and 1-2.**-14>.9999
    print('r/d = 4, 2, 1, 1/4, 1/64 时的区域分歧极限')
    for c in (4,2,1,.25,1/64):
        print(c,atan(2/sqrt(c))/pi)

def phase_rows(seed,m):
    return [sum(((seed>>(i+j-1))&1)<<j for j in range(m) if j!=i) for i in range(m)]
def phased(r,d,dyn,A):
    inp=words(r,d,[0]*r,dyn)
    cases=[]
    upper=[((x>>(i+1))<<(i+1)) for i,x in enumerate(A)]
    for w,_ in inp:
        x=sum(((w>>(4*i+2))&1)<<i for i in range(r))
        y=sum(((w>>(4*r+2*j))&1)<<(r+j) for j in range(d))
        cases.append((w,(-1)**((mix(upper,x|y)&(x|y)).bit_count())))
    return cases
def exact_small():
    # 遍历小图的所有逻辑 Hankel 程序和每个 F,H,C 类型。
    # 静态用可见偶串到隐藏偶串对偶的秩。动态只断言充分条件。
    total=0;miss=0;examples=0
    for r,d in ((1,2),(2,2),(2,3),(3,2)):
        seeds=1<<(2*(r+d)-3)
        patterns=list(product('FHC',repeat=r+d))
        count=[Counter(),Counter()]
        for seed in range(seeds):
            A=phase_rows(seed,r+d)
            rd=phased(r,d,True,A);sd=phased(r,d,False,A)
            for s in patterns:
                def part(lo,hi,key):return sum(1<<i for i in range(lo,hi) if s[i]==key)
                FA=part(0,r,'F');HA=part(0,r,'H')
                FB=part(r,r+d,'F');HB=part(r,r+d,'H')
                U=FA.bit_count()-HA.bit_count()
                V=FB.bit_count()-HB.bit_count()
                mask=0
                for i,t in enumerate(s):
                    w,pos=(4,4*i) if i<r else (2,4*r+2*(i-r))
                    mask|=dict(F=(1<<w)-1,H=0,C=1)[t]<<pos
                aa=[A[i]&HA for i in support(FA)]
                lost=rank(aa)!=len(aa) or any(
                    rank(aa+[(A[j]^A[k])&HA])<=len(aa) for j,k in combinations(support(FB),2))
                off=raw_terms(rd,mask)[0].any()
                if not lost:assert not off
                if lost:count[0][s]+=1
                if lost and not off:miss+=1
                if not off:assert 2**U<=d
                first=FB&-FB
                vv=[A[i] for i in support(FA)]+[A[i]^A[first.bit_length()-1] for i in support(FB^first)]
                ker=len(vv)-rank([v&(HA|HB) for v in vv]+[HB])+int(bool(HB))
                raw,N,_=raw_terms(sd,mask)
                assert bool(raw.any())==(ker>0)
                # 无噪声各块等秩。验证所有非零特征值相同的矩阵多项式。
                if ker:
                    count[1][s]+=1
                    deg=1<<ker
                    # 原始 Gram 每个可见串的对角重数 N/n 恒定
                    n=len(raw)
                    assert N%n==0
                    q=N//n
                    R=raw.copy()
                    R.flat[::n+1]+=q
                    assert ((R@R)==(q*deg)*R).all()
                else:assert U+V<=1
                total+=1
        for s in patterns:
            u=s[:r].count('F')-s[:r].count('H')
            v=s[r:].count('F')-s[r:].count('H')
            assert Q(count[0][s],seeds)<=(1+comb(s[r:].count('F'),2))*Q(2)**u
            assert Q(count[1][s],seeds)<=Q(2)**(u+v+1)
            examples+=1
    print('Hankel 二次相位与两种支撑，核判据对照物理偏迹',total,'组。程序族均匀界',examples,'个区域')
    print('动态充分条件没有命中但仍为零的项目数',miss)
    assert miss>0

def root_interval(fun):
    l=Q(0);h=Q(1)
    for i in range(54):
        m=(l+h)/2
        a,b=fun(m)
        if a>0:h=m
        elif b<0:l=m
        else:raise ArithmeticError('根没有分开')
    assert fun(l)[1]<0 and fun(h)[0]>0
    return l,h

def mean_var(p,w,a):
    q=(1-(1-2*p)**w)/2
    c=minus((1,1),energy([q,1-q]))
    def drift(a):
        return minus(mult(c,a**w),((1-a)**w,)*2)
    vals=[(s,plus((1,1),logs(s))) for s in (q,1-q)]
    second=(1-a)**w+a**w*sum(s*max(l*l,h*h) for s,(l,h) in vals)
    mean=drift(a)
    dev=max(max(abs(u-mean[0]),abs(u-mean[1])) for _,pair in vals+[(0,(-1,0))] for u in pair)
    if p==Q(1,10) and a==Q(63,100):assert dev<2
    return drift,second
def both(p,a):
    F,v=mean_var(p,4,a)
    G,w=mean_var(p,2,a)
    A=lambda x:mult(F(x),4)
    S=lambda x:plus(A(x),G(x))
    return A,S,4*v,4*v+w

def finite_noisy():
    p=Q(1,10);a=Q(63,100)
    A,S,v,w=both(p,a)
    for tag,fn,c in [('可达',A,v),('静态',S,w)]:
        print(tag,'任意相位门槛',enclose(root_interval(fn)), 'a = 63% 时漂移',enclose(fn(a)),'二阶矩系数上界',enclose((c,c),12))
    assert A(a)[0]>Q(358,10**5) and S(a)[1]<-Q(634,10**5)
    assert v<Q(292,1000) and w<Q(75,100)
    d=2**21;g=160
    assert 1-(1-2*p)**4>=Q(1,d)
    def bern(t,u):
        b=t*t/(2*(u+2*t/3))
        assert t>0
        # 截断 exp 的正项级数，取倒数后即严格上界
        return b,1/sum(b**i/factorial(i) for i in range(145))
    h1,e1=bern(Q(358,10**5)*d-g-21,Q(292,1000)*d)
    h2,e2=bern(Q(634,10**5)*d-g-80,Q(75,100)*d)
    a1=e1+Q(1,2**g);a2=e2+Q(1,2**79)+Q(1,2**(g//2))
    print('两次 Bernstein 指数',enclose((h1,h1),8),enclose((h2,h2),8))
    print('可达下界的平均亏量与静态平均迹距离的上界',enclose((a1,a1),27),enclose((a2,a2),27))
    assert a1<Q(2,10**19) and a2<Q(1,10**23)
    prog=a2*10**14
    fail=(a1+Q(1,10**14))*10**6/2
    assert prog<Q(1,10**9) and fail<Q(1,10**8)
    print('内线',18*d,'程序族例外与区域例外的上界',enclose((prog,prog),14),enclose((fail,fail),14))
    for j in (2,4,6,8):
        p=Q(1,10**j)
        A,S,_,_=both(p,Q(1,2))
        gap=mult(minus(root_interval(S),root_interval(A)),1/p)
        print('p =',p,'两根之差 / p',enclose(gap,8))
if __name__=='__main__':
    check_bounds()
    fixed()
    finite_noisy()
    exact_small()
    print('OK')