"""15 点接线。三等分、四等分公共相位的精确最优值。
三等分的有限排除使用 Z[ω]，ω²=-1-ω。有理区间实根隔离。
不使用浮点谱或随机搜索作为证明。
"""
import numpy as np
import sympy as sp
from itertools import product,combinations,permutations
from math import comb
from collections import Counter
if not __debug__:raise RuntimeError("请勿使用 -O")
examples={
    3:np.array([0,0,0,0,0,0,0,0,0,2,1,2,2,1,0,0,0,1,1,0,2,0,1,2,0,0,0,1,2,1,2,1,0,2,0,1,0,2,1,2,0,1,2,2,0,0,2,1]).reshape(6,8),
    4:np.array([0,0,0,0,0,0,0,0,0,3,0,1,2,2,3,1,0,1,0,2,0,2,2,3,0,1,2,0,2,3,2,3,0,3,2,2,1,1,0,3,0,2,0,3,2,0,1,2]).reshape(6,8)
}

def confirm_witness():
    for q,C in examples.items():
        r=sp.sqrt(3)*sp.I
        a=[1,(-1+r)/2,(-1-r)/2] if q==3 else [1,sp.I,-1,-sp.I]
        A=sp.Matrix(6,8,[a[v] for v in C.flat])
        X=A[:,:4]
        B=(X.H*X-6*sp.eye(4)).applyfunc(sp.expand)
        F=(A*A.H-8*sp.eye(6)).applyfunc(sp.expand)
        b,f=B.eigenvals(),F.eigenvals()
        print(q,'等分相位指数')
        for row in C:print(''.join(map(str,row)))
        print('旧列谱',b,'全表谱',f)
        if q==3:
            assert b=={-3:1,3:1,0:2} and f=={-5:1,1:5}
        if q==4:
            assert b=={-2:1,2:1,0:2} and f=={-sp.sqrt(10):1,sp.sqrt(10):1,0:4}
        h=sum(k*v for k,v in b.items() if k>0)
        g=sum(k*v for k,v in f.items() if k>0)
        p=sp.Rational(1,2)+h/48;u=sp.Rational(1,2)+g/96
        assert p>u and p=={3:sp.Rational(9,16),4:sp.Rational(13,24)}[q]
        print('p，q，较高值',p,u,max(p,u))

def all_old():
    # 可先将第一列、第一行全化为 0 指数。第二列必须三个符号各两次。
    V=np.array([[0,*v] for v in product(range(3),repeat=5)],dtype=np.int64)
    g=np.zeros((243,243),np.int64)
    counts=[np.sum((V[:,None,:]-V[None,:,:])%3==t,axis=2) for t in range(3)]
    a,b,c=counts;g=a*a+b*b+c*c-a*b-b*c-c*a
    assert np.array_equal(g,g.T) and np.all(g.diagonal()==36)
    assert list(V[44])==[0,0,1,1,2,2]
    common=np.flatnonzero((g[[0,44]]==0).all(axis=0))
    pairs={(int(x),int(y)) for x,y in combinations(common,2) if not g[x,y]}
    assert len(pairs)==12 and len(common)==9
    old=[0,44,104,142]
    # 行置换，选取新的首列，再逐行逐列调相消掉首行首列。
    # 这些变换保持两个谱，且在所有允许补列之间给出双射。
    orbit=set()
    for s in permutations(range(6)):
        h=V[old][:,s];h=(h-h[:,[0]])%3
        for i in range(4):
            idx=(((h-h[i])%3)[:,1:]@np.array([81,27,9,3,1],np.int64)).tolist()
            if 44 in idx:orbit.add(tuple(sorted(j for j in idx if j not in (0,44))))
    assert orbit==pairs
    print('固定前两列后，候选单列',len(common),'正交末两列对',len(pairs),'全与代表等价',old)
    # 非零内积若两列指数和同余，模平方至少 9。不同余时至少 3。
    charge=V.sum(axis=1)%3
    assert min(g[(g>0)&(charge[:,None]==charge)])==9
    assert min(g[charge[:,None]!=charge])==3
    return V,g,old

def candidates(g,old):
    costs=g[old].sum(axis=0)
    order=np.argsort(costs,kind='stable')
    u=costs[order]
    pairs=g[np.ix_(order,order)]
    counts=Counter()
    # 已有列的代价 T，加一列 j 所需的全部代价 z[j]。
    # 按 u 排好序并且允许重复选列。其余每列至少要付 u[j]。
    def descend(selected,lo,T,z):
        m=4-len(selected)
        assert m>0
        if m==1:
            choices=np.flatnonzero(T+z[lo:]<88)+lo
            counts['最后一列排除']+=len(z)-lo-len(choices)
            for j in choices:yield [order[t] for t in selected+[j]]
            return
        for j in range(lo,len(z)):
            if T+m*u[j]>=88:
                counts['全段排除']+=comb(len(z)-j+m-1,m)
                break
            if T+z[j]+(m-1)*u[j]>=88:
                counts['单枝排除']+=comb(len(z)-j+m-2,m-1)
                continue
            yield from descend(selected+[j],j,T+z[j],z+pairs[j])
    Y=np.array(list(descend([],0,0,u)))
    assert len(Y)==666033 and len(Y)+sum(counts.values())==comb(246,4)
    # 再核对使用较小阈值 84 时的结果，足够单独证明 9/16 下界。
    prices=costs[Y].sum(axis=1)+sum(g[Y[:,i],Y[:,j]] for i,j in combinations(range(4),2))
    assert np.all(prices<88) and np.count_nonzero(prices<84)==149532
    print('仅检查价格小于 84 的多重集数',np.count_nonzero(prices<84))
    print('未约简总列多重集数',comb(246,4),'以平方和下界排除',sum(counts.values()),'余下',len(Y))
    print('排除细分',dict(counts))
    return Y

def traces(V,old,Y):
    # 6×6 复 Hermitian 矩阵 F = AA* -8I；先算一次对角，再构造所有非对角。
    # (a,b) 表示 a+bω。输入每个系数绝对值不超过 8。若现有界 L，每次乘 F 后
    # 绝对值不超过 6*3*8*L。直到六次幂并取迹，连中间整数也小于 2^63。
    assert 6*8*(6*3*8)**5<2**63
    H=Counter()
    for st in range(0,len(Y),4000):
        W=Y[st:st+4000]
        Z=np.column_stack([np.tile(old,(len(W),1)),W])
        A=V[Z].transpose(0,2,1)
        D=(A[:,:,None,:]-A[:,None,:,:])%3
        a,b,c=[(D==k).sum(axis=3,dtype=np.int64) for k in range(3)]
        U=a-c-8*np.eye(6,dtype=np.int64)
        V1=b-c
        assert np.all(abs(U)<=8) and np.all(abs(V1)<=8)
        x,y=U,V1
        powers=[]
        for j in range(2,7):
            x,y=x@U-y@V1,x@V1+y@U-y@V1
            assert np.all(np.trace(y,axis1=1,axis2=2)==0)
            powers.append(np.trace(x,axis1=1,axis2=2))
        assert np.all((powers[0]>=30)&(powers[0]<80))
        keys,times=np.unique(np.array(powers).T,axis=0,return_counts=True)
        H.update({tuple(map(int,k)):int(v) for k,v in zip(keys,times)})
    assert sum(H.values())==len(Y) and len(H)==530
    return H

def digest(hist):
    import hashlib
    raw=''.join(','.join(map(str,p))+':'+str(n)+'\n' for p,n in sorted(hist.items()))
    value=hashlib.sha256(raw.encode('ascii')).hexdigest()
    print('多项式与重数摘要',value)
    return value

def certify(H):
    # F 的 6 个本征值全实。用牛顿恒等式恢复首一特征多项式。
    x=sp.Symbol('x')
    out=[];hist={}
    for t,count in sorted(H.items()):
        traces=(0,0,*t)
        a=[1]
        for k in range(1,7):
            z=-sum(a[k-j]*traces[j] for j in range(1,k+1))
            assert z%k==0
            a.append(z//k)
        assert tuple(a) not in hist
        hist[tuple(a)]=count
        f=sp.Poly(a,x,domain=sp.ZZ)
        intervals=f.intervals(eps=sp.Rational(1,10000))
        assert sum(n for (l,r),n in intervals)==6
        lo=sum(max(0,l)*n for (l,r),n in intervals)
        hi=sum(max(0,r)*n for (l,r),n in intervals)
        assert lo>6,(t,intervals)
        out.append((lo,hi,count,f))
    assert digest(hist)=='2dbf46f9a3864ba66a05747cbc456b082463e25e9e04384c8b1c26c9b5ee420e'
    print('特征多项式种类',len(out),'最小的正谱和下界、上界及对应矩阵数',min(out,key=lambda s:s[0])[:3])
    out.sort(key=lambda s:s[0])
    assert out[0][1]<out[1][0] and out[0][3].as_expr()==sp.expand((x-1)**3*(x+2)*(x**2+x-14))
    print('最小的一组与其余各组分开。次小下界',out[1][0])
    print('最小组多项式',sp.factor(out[0][3].as_expr()))
    print('三等分时旧列若两两正交，全表正谱和必大于 6。因此最佳较高率为 9/16。')

if __name__=='__main__':
    confirm_witness()
    V,g,old=all_old()
    Y=candidates(g,old)
    certify(traces(V,old,Y))
    # 三等分第一轮完全隐去的达界例。用实际相位再核验特征多项式。
    r=sp.sqrt(3)*sp.I;roots=[1,(-1+r)/2,(-1-r)/2]
    rows=V[[*old,238,231,174,190]].T
    print('三等分强制第一轮隐去的相位指数')
    for row in rows:print(''.join(map(str,row)))
    C=sp.Matrix(6,8,[roots[v] for v in rows.flat])
    X=C[:,:4]
    assert (X.H*X-6*sp.eye(4)).applyfunc(sp.expand)==sp.zeros(4)
    E=(C*C.H-8*sp.eye(6)).applyfunc(sp.expand)
    x=sp.Symbol('x')
    assert E.charpoly(x).as_expr()==sp.expand((x-1)**3*(x+2)*(x**2+x-14))
    assert (5+sp.sqrt(57))**2<4*40
    print('两个三等分边界点核验通过')
    print('OK')