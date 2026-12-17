"""己附录。单灯、多个菱形接一个共同的末段，使用同一张二元相位表。
所有概率包络经整数或分数计算。大例子只对所列程序和掩码逐位验秩。
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt,asin,pi,sqrt
from collections import defaultdict
from pathlib import Path
from 临界值 import energy,minus,plus,mult,enclose
import numpy as np
if not __debug__: raise RuntimeError('请勿使用 -O')

def support(s):
    while s:
        k=s&-s;yield k.bit_length()-1
        s^=k

def rank(rows):
    R={}
    for w in rows:
        while w:
            j=w.bit_length()-1
            if j not in R:
                R[j]=w
                break
            w^=R[j]
    return len(R)

def reverse(w,d):return int(bin(w)[2:].zfill(d)[::-1],2)
def rows(seed,r,d):
    return [reverse((seed>>i)&((1<<d)-1),d) for i in range(r)]

def split(cols,key):
    return sum(1<<i for i,t in enumerate(cols) if t==key)

def dim(A,FA,HA,FB,HB):
    # 秩从 H_B 的全一向量起算，等价于在商空间取像。
    rx=rank([HB]+[A[i]&HB for i in support(FA)])-int(bool(HB))
    ry=rank([FB]+[A[i]&FB for i in support(HA)])-int(bool(FB))
    kx=FA.bit_count()-rx
    ky=max(0,FB.bit_count()-1)-ry
    assert kx>=0 and ky>=0
    return kx,ky

def mix(A,x):
    z=0
    for i in support(x):z^=A[i]
    return z

def direct_rank(seed,r,d,FA,HA,FB,HB):
    # 独立地用乙区偶串的基的像，不逆转行。
    def even_image(a,b):
        if not a:return 0
        h=(a&-a).bit_length()-1
        ys=(a^(1<<h))
        return rank(((seed>>(d-1-j))^(seed>>(d-1-h)))&b for j in support(ys))
    kx=FA.bit_count()-even_image(HB,FA)
    ky=max(0,FB.bit_count()-1)-even_image(FB,HA)
    return kx,ky

def words(r,d,A,dynamic=False):
    data=[]
    for x in range(1<<r):
        ax=sum((12 if x>>i&1 else 3)<<(4*i) for i in range(r))
        for y in range(1<<d):
            if y.bit_count()%2!=1 or (dynamic and y.bit_count()!=1):continue
            by=sum(3<<(4*r+2*j) for j in support(y))
            data.append((ax|by,(-1)**((mix(A,x)&y).bit_count())))
    return data

def raw_terms(data,mask):
    # 直接只保留隐藏串相同的项。物理计算基上的迹范数，不读秩公式。
    V={};H=defaultdict(list)
    for w,s in data:
        v=V.setdefault(w&mask,len(V))
        H[w&~mask].append((v,s))
    a=np.zeros((len(V),len(V)),np.int64)
    for x in H.values():
        for i,s in x:
            for j,t in x:
                if i!=j:a[i,j]+=s*t
    return a,len(data),list(V)

def physical(result,p):
    D,total,strings=result
    if not D.any():return 0.
    Q0=1-2*p
    if p:
        D=D*np.array([[Q0**((i^j).bit_count()) for i in strings] for j in strings])
    return abs(np.linalg.eigvalsh(D)).sum()/(2*total)

def outcomes(A,xrows,ycols,quotient,even,p):
    # xrows 为输入位索引，ycols 为输出掩码。甲的信道传入 M 的转置。
    out=defaultdict(float)
    norm=0
    for x in range(1<<xrows.bit_count()):
        if even and x.bit_count()%2:continue
        z=mix(A,sum((1<<j) for i,j in enumerate(support(xrows)) if x>>i&1))&ycols
        norm+=1
        for y in range(1<<ycols.bit_count()):
            bits=sum((1<<j) for i,j in enumerate(support(ycols)) if y>>i&1)
            w=z^bits
            if quotient:w=min(w,w^ycols)
            out[w]+=p**y.bit_count()*(1-p)**(ycols.bit_count()-y.bit_count())
    n=1<<max(0,ycols.bit_count()-int(quotient))
    assert len(out)==n and abs(sum(out.values())-norm)<1e-9
    return np.array(list(out.values()))/norm

def classical(A,d,FA,HA,FB,HB,p):
    B=[sum((row>>i&1)<<j for j,row in enumerate(A)) for i in range(d)]
    C=outcomes(B,HB,FA,False,True,(1-(1-2*p)**4)/2)
    D=outcomes(A,HA,FB,True,False,(1-(1-2*p)**2)/2)
    U=np.kron(C,D)
    return abs(U-1/len(U)).sum()/2

def check_small():
    r,d=2,3
    trials=0;error=0
    # 遍历所有对角种子。每种三级类型取一个实际物理掩码。
    for z in range(1<<(r+d-1)):
        A=rows(z,r,d)
        data=words(r,d,A)
        for mask in product('FHC',repeat=r+d):
            ax=mask[:r];by=mask[r:]
            FA,HA,FB,HB=split(ax,'F'),split(ax,'H'),split(by,'F'),split(by,'H')
            u=sum(dict(F=15,H=0,C=1)[v]<<(4*i) for i,v in enumerate(ax))
            u+=sum(dict(F=3,H=0,C=1)[v]<<(4*r+2*j) for j,v in enumerate(by))
            raw=raw_terms(data,u)
            k=dim(A,FA,HA,FB,HB)
            assert k==direct_rank(z,r,d,FA,HA,FB,HB)
            for p in (0,.1,.49):
                a=physical(raw,p)
                b=classical(A,d,FA,HA,FB,HB,p)
                if p==0:assert abs(a-(1-2.**(-sum(k))))<1e-12
                error=max(error,abs(a-b));trials+=1
    assert error<1e-12
    print('共同末段，所有 16 种小型 Toeplitz 程序。直接偏迹与两路经典分布',trials,'项，最大误差',error)

def local_min(r,d,A):
    # 静态全部奇串。按翻转集合求最小支撑，再独立枚举部分可见的下界。
    dx=min(4*x.bit_count()+min(mix(A,x).bit_count(),d-mix(A,x).bit_count()) for x in range(1,1<<r))
    dy=min(2*y.bit_count()+sum((u&y).bit_count()%2 for u in A) for y in range(1,1<<d) if not y.bit_count()%2)
    m=4*r+2*d
    weights=0
    for mask in product("FHC",repeat=r+d):
        ax=mask[:r];by=mask[r:]
        FA,HA,FB,HB=split(ax,'F'),split(ax,'H'),split(by,'F'),split(by,'H')
        count=4*FA.bit_count()+2*FB.bit_count()+mask.count('C')
        if sum(dim(A,FA,HA,FB,HB)):
            m=min(m,count)
            if count==5:weights+=4**ax.count('C')*2**by.count('C')
    assert m==min(dx,dy)
    return dx,dy,m,weights

def short():
    A=[9,10,12]
    x,y,L,w=local_min(3,5,A)
    assert (x,y,L,w)==(6,5,5,12)
    static=words(3,5,A);dynamic=words(3,5,A,True)
    ok1=physical(raw_terms(dynamic,15),0)
    ok2=physical(raw_terms(static,15),0)
    ok3=physical(raw_terms(static,1|(3<<12)|(3<<20)),0)
    print('原始偏迹得分',ok1,ok2,ok3)
    assert abs(ok1-.1)<1e-12 and ok2==0 and abs(ok3-.5)<1e-12
    for z in range(16):local_min(2,3,rows(z,2,3))
    print('20 点接线，允许跨两区观察。静态最少线',L,'静态最低五线集合数',w,'动态单圈、静态单圈、静态混合五线的迹距离',ok1,ok2,ok3)

def threshold():
    p=Q(1,10)
    for name,z in [('甲',4),('乙',2)]:
        q=(1-(1-2*p)**z)/2
        cap=minus((Q(1),Q(1)),energy([q,1-q]))
        def drift(a):
            return (minus(mult(cap,4*a**4),((1-a)**2,)*2) if z==4
                    else minus(mult(cap,a**2),(4*(1-a)**4,)*2))
        l,h=Q(0),Q(1)
        for _ in range(52):
            m=(l+h)/2
            if drift(m)[0]>0:h=m
            elif drift(m)[1]<0:l=m
            else:raise ArithmeticError()
        assert drift(l)[1]<0 and drift(h)[0]>0
        print(name,'p=10% 熵余量',enclose(cap),'门槛',enclose((l,h)))
        for a in [Q(9,20),Q(1,2),Q(11,20),Q(3,5)]:
            print(name,'a =',a,'漂移',enclose(drift(a),10))
    v=Q(4*15,16**2)+Q(3,4**2)
    c=Q(4,16**2)+Q(1,4**2)
    assert v==Q(27,64) and c==Q(5,64)
    print('无噪声 1/2 处方差、协方差、相关系数、静态极限',v,c,c/v,7/8-asin(float(c/v))/(4*pi))

def mgf(a,d,z):
    A=(1+(z-1)*a**4)**4*(1-(1-1/z)*(1-a)**2)
    B=(1+(z-1)*a**2)*(1-(1-1/z)*(1-a)**4)**4
    return z*A**d+B**d,A,B

def sqrt_up(x,q=10**16):
    n=isqrt((x*q*q).numerator//(x*q*q).denominator)
    assert n*n<=x*q*q<(n+1)**2
    return Q(n+1,q)

def bin_tail(n,num,den,h):
    # 严格小于 h。第 i 项 t 是二项概率乘 den^n 后的整数。
    t=(den-num)**n
    total=0
    for i in range(h):
        total+=t
        t,rem=divmod(t*num*(n-i),(den-num)*(i+1))
        assert rem==0
    return Q(total,den**n)

def bcoef():
    t=Q(4,5)**4
    return (sqrt_up(1+t)+sqrt_up(1-t))/2

def finite():
    d=4096;r=4*d;a=Q(9,20)
    prob,A,B=mgf(a,d,Q(3,2))
    assert prob<Q(331,10**47)
    tail=bin_tail(r,6561,160000,566)
    assert tail<Q(8657,10**9)
    beta=bcoef()
    assert 32*beta**566<Q(1,10000)
    err=32*(1-a**4*(1-beta))**r
    assert err<Q(10732,10**9)
    assert 1-tail-Q(1,10**20)>Q(99999134,10**8)
    print('4096 末支路。两个指数底数',float(A),float(B),'非零核概率上界',float(prob))
    print('至少 566 段的失败概率',float(tail),'系数上界',float(beta),'条件误判率上界',float(32*beta**566))
    print('动态平均误判率上界',float(err),'同一区域两事联合概率下界（好程序）',float(1-tail-Q(1,10**20)))
    # 同一个程序还能保证任意小区域的静态不可见性。
    u=Q(1,5);ra=(1+u**4)**4*(1+u)/2;rb=(1+u*u)*(1+u)**4/16
    def bad(n):return (2*ra**n+rb**n)*5**(n//4)
    assert bad(4096)<Q(1,10**160)
    print('静态最少线数低于 1024 的程序比例上界',float(bad(4096)))
    assert 1-Q(4096,2**21)==Q(511,512)

def example():
    # 文件从固定伪随机样例导出，本段证书只声称这一对输入成立。
    root=Path(__file__).resolve().parents[2]/'04-实验'
    d=4096;r=4*d
    def load(name,n):
        raw=[s for s in (root/name).read_text('utf-8-sig').splitlines() if s and not s.startswith('#')]
        v=''.join(raw)
        assert len(v)==n and set(v)=={'0','1'}
        return int(v[::-1],2)
    seed=load('末段相位.txt',r+d-1)
    mask=load('末段可见.txt',4*r+2*d)
    A=rows(seed,r,d)
    def typ(offset,w,n):
        return ''.join('H' if not t else 'F' if t==(1<<w)-1 else 'C' for j in range(n)
                       for t in [(mask>>(offset+w*j))&((1<<w)-1)])
    a,b=typ(0,4,r),typ(4*r,2,d)
    FA,HA,FB,HB=split(a,'F'),split(a,'H'),split(b,'F'),split(b,'H')
    counts=[m.bit_count() for m in (FA,HA,FB,HB)]
    ker=dim(A,FA,HA,FB,HB)
    assert ker==direct_rank(seed,r,d,FA,HA,FB,HB)==(0,0)
    assert counts[0]>=566
    print('随稿实例。种子长度',r+d-1,'非零相位门数',sum(u.bit_count() for u in A))
    print('掩码长度',4*r+2*d,'实际可见',mask.bit_count(),'甲全、甲藏、乙全、乙藏',counts,'静态核维',ker)
    print('同一区域静态最优率 1/2，动态 p=10% 的条件误判上界',float(32*bcoef()**counts[0]))

def bin_decision(n,w):
    # 只保留每段一项二元读数。直接对二项分布取似然较大的一侧。
    u,v=w.numerator,w.denominator
    t=(v-u)**n;S=2**n;D=v**n
    coeff=1;error=0;cut=0
    for i in range(n+1):
        if t*S<D:cut=i+1
        error+=min(t*S,D)*coeff
        if i!=n:
            t,rem=divmod(t*u,v-u);assert rem==0
            coeff,rem=divmod(coeff*(n-i),i+1);assert rem==0
    return 1-Q(error,2*S*D),cut

def repeat():
    print('10 段无噪声，强侧动态甲、静态乙',float(1-Q(5,8)**10/2),float(1-Q(1,2)**11))
    t=Q(4,5)**4
    a=Q(1,2)+3*(t+t**3)/20;b=(1+t*t)/2
    for u in (a,b):
        res,cut=bin_decision(1050,u)
        assert res>Q(99,100)
        print('重复 1050 段，10% 翻相，二元事件率',u,'临界成功次数',cut,'实测方案得分',enclose((res,res),12))

if __name__=='__main__':
    short()
    repeat()
    threshold()
    check_small()
    finite()
    example()
    print('OK')