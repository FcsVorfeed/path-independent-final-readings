"""有限无噪声链的判别上下界。最优下界用饱和的游走，随机图上界用两个秩。
每步用整数固定点从下取整，单向包络；小例另用 Fraction 和穷举交叉核对。
"""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
from math import sqrt
from 区间 import rank2,graph,cut,delta,critical
if not __debug__:raise RuntimeError('请勿使用 -O')

def hard(s,x,b):
    """下界的差截断。权重在上端继续加一时打五折。"""
    q=s+(x=='F')-(x=='H')
    return [(max(-b,min(q,b)),Q(1,2) if q>b else Q(1))]

def soft(state,x,b):
    """上界。i,j 分别为左核与右投影维数，均为 0..b。遗漏概率是折扣。"""
    i,j=state
    if x=='C':return [(state,Q(1))]
    if x=='F':
        u=Q(1,1<<(b-j));v=Q(1,1<<(b-i))
        opts=[((i,j+1),1-u),((i+1,j),u*(1-v)),(state,u*v/2)]
    else:
        u=Q(1,1<<i);v=Q(1,1<<j)
        opts=[((i-1,j),1-u),((i,j-1),u*(1-v)),(state,u*v)]
    return [(z,r) for z,r in opts if r]

def exact(seq,b,method):
    D={(0,b) if method is soft else 0:Q(1)}
    for x in seq:
        new=defaultdict(Q)
        for z,p in D.items():
            for y,q in method(z,x,b):new[y]+=p*q
        D=new
    return sum(p/(1<<(a[0] if method is soft else max(0,a))) for a,p in D.items())

def small():
    num=0;seeds=0;worst=0
    for n in range(1,6):
        for s in product('FHC',repeat=n):
            F=[j for j,x in enumerate(s) if x=='F']
            H=[j for j,x in enumerate(s) if x=='H']
            for b in range(4):
                pred=exact(s,b,soft);bound=exact(s,b,hard)
                assert pred<=bound==Q(1,1<<delta(s,b))
                num+=1
                # 给每个位置选 u、v。只需实际参与交叉的 u,v。
                tags=set()
                for f,h in product(F,H):
                    tags.add((min(f,h),0));tags.add((max(f,h),1))
                tags=sorted(tags)
                if b*len(tags)>14:continue
                acc=0
                for vals in product(range(1<<b),repeat=len(tags)):
                    d=dict(zip(tags,vals))
                    es=[(f,h) for f,h in product(F,H) if (d[min(f,h),0]&d[max(f,h),1]).bit_count()&1]
                    A=graph(n,es)
                    acc+=1<<cut(A,F,H);seeds+=1
                assert pred==Q(acc,1<<(len(F)+b*len(tags)))
    print('有限秩递推：小尺寸格局',num,'穷举有效种子',seeds)

def table(b,a=Q(1,2),steps=1024,method=soft,power=75,all_steps=False,zero=False):
    """以 2^power 为单位沿转移矩阵从下取整。输出精确有理数上下界。"""
    if not isinstance(a,Q) or not 0<=a<=1:raise ValueError('a 须为 0 到 1 的 Fraction')
    scale=1<<power
    weights={'F':a**4,'H':(1-a)**4,'C':1-a**4-(1-a)**4}
    states=(list(product(range(b+1),repeat=2)) if method is soft else list(range(-b,b+1)))
    start=(0,b) if method is soft else 0
    index={z:i for i,z in enumerate(states)}
    # 统一每一行的公共分母，按输出坐标加完再整除。
    denom=a.denominator**4<<(2*b+1)
    coeff=[[] for _ in states];out=[]
    for i,z in enumerate(states):
        accum=defaultdict(Q)
        for x,p in weights.items():
            for y,q in method(z,x,b):
                if zero and x=='F' and y==z:continue
                if p*q:accum[index[y]]+=p*q
        for j,c in accum.items():
            r=c*denom
            assert r.denominator==1 and r>0
            coeff[j].append((i,r.numerator))
        assert sum(accum.values())<=1
        residual=z[0] if method is soft else max(z,0)
        out.append(0 if zero and residual>0 else 1<<(b-residual))
    v=[0]*len(states);v[index[start]]=scale
    shift=denom.bit_length()-1 if denom.bit_count()==1 else None
    for t in range(1,steps+1):
        if shift is not None:v=[sum(v[i]*c for i,c in row)>>shift for row in coeff]
        else:v=[sum(v[i]*c for i,c in row)//denom for row in coeff]
        if t==steps or all_steps:
            low=Q(sum(p*w for p,w in zip(v,out)),scale<<b)
            high=low+Q(t*len(states),scale)
            # P=1-E[2^(-亏空)]/2，转换时注意反向。
            if zero:yield t,low,min(Q(1),high)
            else:yield t,max(Q(1,2),1-high/2),1-low/2

def rigorous(x,up,places=8):
    base=10**places
    z=-(-x*base//1) if up else x*base//1
    return f'{z//base}.{z%base:0{places}d}'

def ranges(n,b,a=Q(1,2)):
    _,lo,_=next(table(b,a,n,hard));_,_,hi=next(table(b,a,n,soft))
    assert lo<=hi
    return lo,hi

def upper_tail_bad(a,n,b,limit,power=80):
    """固定掩码的最小亏空≤limit 的区域概率的严格包围。
    q 只增不减，超过 limit 的历史可直接去掉，不靠 Markov 不等式。"""
    denom=a.denominator**4
    f=a.numerator**4;h=(a.denominator-a.numerator)**4;r=denom-f-h
    size=2*b+1
    v=[[0]*size for _ in range(limit+1)]
    v[0][b]=1<<power
    for _ in range(n):
        w=[[0]*size for _ in v]
        for q,row in enumerate(v):
            for i,wt in enumerate(row):
                if not wt:continue
                w[q][i]+=r*wt
                w[q][max(0,i-1)]+=h*wt
                if i<size-1:w[q][i+1]+=f*wt
                elif q<limit:w[q+1][i]+=f*wt
        v=[[x//denom for x in row] for row in w]
    dist=[0]*(limit+1)
    for q,row in enumerate(v):
        for i,wt in enumerate(row):
            d=q+max(0,i-b)
            if d<=limit:dist[d]+=wt
    vals=[]; err=n*size*(limit+1)
    for i in range(limit+1):
        acc=sum(dist[:i+1])
        vals.append((Q(acc,1<<power),Q(acc+err,1<<power)))
    return vals

def compare():
    num=0
    for b,a in product(range(4),(Q(0),Q(2,5),Q(1,2),Q(11,20),Q(1))):
        weights={'F':a**4,'H':(1-a)**4,'C':1-a**4-(1-a)**4}
        for method in (hard,soft):
            for n,low,high in table(b,a,5,method,power=48,all_steps=True):
                v=sum(prodq(weights[i] for i in s)*exact(s,b,method) for s in product('FHC',repeat=n))
                assert low<=1-v/2<=high
                num+=1
    for b in (0,1,2):
        for n in range(1,6):
            a=Q(11,20)
            weights={'F':a**4,'H':(1-a)**4,'C':1-a**4-(1-a)**4}
            for method in (hard,soft):
                _,low,high=next(table(b,a,n,method,zero=True))
                records={}
                for s in product('FHC',repeat=n):
                    pt=prodq(weights[i] for i in s)
                    if method is hard:
                        prob=delta(s,b)==0
                    else:
                        D={(0,b):Q(1)}
                        for x in s:
                            new=defaultdict(Q)
                            for z,p in D.items():
                                for y,q in soft(z,x,b):
                                    if x=='F' and y==z:continue
                                    new[y]+=p*q
                            D=new
                        prob=sum(p for (i,j),p in D.items() if not i)
                    records[s]=pt*prob
                assert low<=sum(records.values())<=high
            for t,(l,r) in enumerate(upper_tail_bad(a,n,b,3)):
                assert l<=sum(prodq(weights[i] for i in s) for s in records if delta(s,b)<=t)<=r
    print('固定点包络与全掩码有理数递推比对',num)

def prodq(ps):
    result=Q(1)
    for p in ps:result*=p
    return result

def data():
    print('a,p,n,b,严格下界,严格上界,临界极限参考值')
    for n in (100,400,1600,6400):
        for l in ('0.1','0.2','0.25','0.5'):
            b=int(Q(l)*int(sqrt(n)))
            if Q(l)*int(sqrt(n))!=b:continue
            low,high=ranges(n,b)
            print('0.5,0,%d,%d,%s,%s,%.9f'%(n,b,rigorous(low,0),rigorous(high,1),critical(float(l))),flush=True)
    print('非临界参数')
    for n,b,a in product([100,1000],[0,4,12],[Q(2,5),Q(9,20),Q(11,20),Q(3,5)]):
        low,high=ranges(n,b,a)
        print('%s,0,%d,%d,%s,%s'%(float(a),n,b,rigorous(low,0),rigorous(high,1)))

if __name__=='__main__':
    small();compare()
    for z in [Q(2,5),Q(9,20),Q(11,20)]:
        for method in [soft,hard]:
            _,A,B=next(table(12,z,1000,method,zero=True))
            print('零亏空概率',float(z),method.__name__,rigorous(A,False,12),rigorous(B,True,12))
        if z==Q(9,20):
            # 这是另一种按可见区域计数选图的保证。下面的联合界只使用按平均胜率选出的图。
            assert next(table(12,z,1000,soft,zero=True))[1]>Q(99699,100000)
    for i,(l,r) in enumerate(upper_tail_bad(Q(11,20),1000,12,25)):
        print(f'55% δ≤{i} 的概率',rigorous(l,False,12),rigorous(r,True,12))
    u=next(table(12,Q(9,20),1000,soft))[2]
    v=upper_tail_bad(Q(11,20),1000,12,25)[15][1]
    assert 1-4*(u-Q(1,2))-v>Q(99602029,10**8)
    print('同一图、嵌套区域，前者任意份不可辨，后者一份至少 1−2^-17，联合概率下界',
          rigorous(1-4*(u-Q(1,2))-v,False,10))
    data()
    print('OK')