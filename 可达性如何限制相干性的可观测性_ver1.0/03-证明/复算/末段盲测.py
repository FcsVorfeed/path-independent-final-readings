"""己 18–21。两次平移比对、重复计数和有限份精确式。
用整数计数和分数核验。小规模另枚举全部任意列映射对比最差分数。"""
from math import comb,prod,pi,asin,sqrt,log
from itertools import product
from collections import Counter
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("请勿使用 -O")

def shift(b):
    d=10*b
    J=tuple(range(4*b))+tuple(range(7*b,11*b))
    assert len(J)==8*b
    S=sum(1<<i for i in J)
    low=d
    for k in range(d):
        value=2*max(4*b-k,0)+max(4*b-abs(k-7*b),0)
        assert value==(S&(S>>k)).bit_count()
        low=min(low,value)
    assert low==b
    # 在两份中，与真位移对应的每一对物理符号使用同一位种子。
    if b<=4:
        for x,y in product(range(d),repeat=2):
            l=y-x
            pairs=[(i,i+l) for i in J if i+l in J]
            assert len(pairs)>=b
            assert all(d-1+i-x==d-1+j-y for i,j in pairs)
            assert len({i for i,j in pairs})==len({j for i,j in pairs})==len(pairs)
    return min(Q(1,2),Q(2*d-1,2**(b+1)))

def occupancy(m,n):
    # 逐次投入，记录恰好 j 种标签的有序串数。
    a=[1]
    for _ in range(n):
        t=[0]*(len(a)+1)
        for i,v in enumerate(a):
            t[i]+=i*v
            t[i+1]+=(m-i)*v
        a=t
    assert min(a)>=0 and sum(a)==m**n
    return a

def chance(d,D,n):
    assert 1<=d<=D and n>=1
    a=occupancy(d,n);c=occupancy(D,n)
    u=d**n;v=D**n
    flags=[a[j]*v>=c[j]*u for j in range(1,min(D,n)+1)]
    assert flags==sorted(flags,reverse=True)
    return Q(sum(max(x*v,y*u) for x,y in zip(a,c)),2*u*v),sum(flags)

def brute(d,D,n):
    best,cut=chance(d,D,n)
    counts=Counter()
    for columns in product(range(D),repeat=d):
        c=sum(len({columns[i] for i in ids})<=cut for ids in product(range(d),repeat=n))
        counts[c]+=1
    err=sum(occupancy(D,n)[:cut+1])
    assert (Q(min(counts),d**n)+1-Q(err,D**n))/2==best
    assert min(counts)==sum(occupancy(d,n)[:cut+1])

def threshold(b):
    d=10*b;D=2**(8*b)
    n=1
    while prod(range(d-n+1,d+1))*3>2*d**n:n+=1
    assert chance(d,D,n-1)[0]<Q(2,3)
    v,c=chance(d,D,n)
    while v<Q(2,3):
        n+=1;v,c=chance(d,D,n)
    print('末段支路',d,'可见菱形',8*b,'普通未知二元表首次到 2/3 所需份数',n,
          '此时阈值 J ≤',c,'最优保证约',float(v),'平移检验误判率上界',float(shift(b)))
    return n

def size():
    # 在无噪声的 4100 支路例中，给出有限份的严格比较。
    d=4100;D=2**3280
    n=threshold(410)
    assert n==59 and Q(8199,2**411)<Q(1,10**119)
    prev,j0=chance(d,D,n-1);now,j=chance(d,D,n)
    assert Q(6665345,10**7)<prev<Q(6665346,10**7) and Q(6712518,10**7)<now<Q(6712519,10**7)
    print('前一份数和当前保证',float(prev),float(now))
    for b in (5,10,50,100):threshold(b)
    const=sqrt(2*log(1.5))
    print('份数/√d 极限',const)
    # 临界窗口的两种方差来自单元 F,H 指示。计算相关常数。
    mean=Q(0);Cov=Q(0);Var1=Q(0);Var2=Q(0)
    for k,count in ((4,4),(2,1)):
        pairs=[]
        for x in range(1<<k):
            u,v=int(x==(1<<k)-1),int(x==0)
            pairs.append((u,-v) if k==4 else (-v,u))
        ex=lambda z:sum(z,Q(0))/len(pairs)
        m=ex(i for i,j in pairs);l=ex(j for i,j in pairs)
        mean+=m*count
        Cov+=count*ex((i-m)*(j-l) for i,j in pairs)
        Var1+=count*ex((i-m)**2 for i,j in pairs)
        Var2+=count*ex((j-l)**2 for i,j in pairs)
    assert mean==0 and Var1==Var2==Q(27,64) and Cov==Q(5,64)
    print('协方差矩阵',Var1,Cov,Cov,Var2,'双临界胜率',7/8-asin(float(Cov/Var1))/(4*pi))

if __name__=='__main__':
    for d,D in [(2,2),(2,3),(2,4),(3,4),(3,5),(4,5)]:
        for n in range(1,6):brute(d,D,n)
    print('全部列分配和有序抽样逐项验证，共 30 种参数。')
    for b in [1,2,3,4,6,7,11,29,91]:shift(b)
    size()
    print('OK')