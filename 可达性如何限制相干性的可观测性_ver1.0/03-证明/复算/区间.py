"""甲附录的有限验证。实际物理态偏迹、二元秩统计、固定掩码最优解、临界级数。
不依赖精确解搜索的输出生成输入。需要 NumPy。
"""
from math import comb,cos,pi,exp,sqrt
from itertools import combinations,product,permutations
from fractions import Fraction as Q
from functools import lru_cache
import numpy as np

if not __debug__: raise RuntimeError("请勿使用 -O")

def rank2(rows):
    b={}
    for x in rows:
        while x:
            j=x.bit_length()
            if j in b:x^=b[j]
            else:b[j]=x;break
    return len(b)

def cut(A,X,Y):
    m=sum(1<<i for i in Y)
    return rank2([A[i]&m for i in X])

def graph(n,es):
    A=[0]*n
    for i,j in es:
        assert i!=j
        A[i]|=1<<j; A[j]|=1<<i
    return A

def diagonal(A,F,H,p):
    q=(1-(1-2*p)**4)/2
    n=len(F);tot=1<<n
    noise=np.array([q**x.bit_count()*(1-q)**(n-x.bit_count()) for x in range(tot)])
    w=np.zeros(tot)
    for y in range(1<<len(H)):
        h=sum(1<<j for k,j in enumerate(H) if y>>k&1)
        z=sum(((A[i]&h).bit_count()&1)<<k for k,i in enumerate(F))
        w+=noise[np.arange(tot)^z]/(1<<len(H))
    tv=.5*abs(w-1/tot).sum()
    if p==0: assert abs(tv-(1-2**(cut(A,F,H)-n)))<1e-13
    return tv

def direct(A,s,p):
    # 实体线，菱形 0=0011 或 1=1100；偏迹按隐藏串直接累加。
    n=len(A);terms=[]
    for x in range(1<<n):
        word=sum((12 if x>>i&1 else 3)<<(4*i) for i in range(n))
        sign=(-1)**sum((A[i]&x&((1<<i)-1)).bit_count() for i in range(n) if x>>i&1)
        terms.append((word&s,word&~s,sign))
    Y={v:i for i,v in enumerate(sorted({v for v,_,_ in terms}))}
    Z={h:i for i,h in enumerate(sorted({h for _,h,_ in terms}))}
    V=np.zeros((len(Y),len(Z)))
    for u,h,b in terms:V[Y[u],Z[h]]=b
    M=V@V.T/(1<<n);M-=np.diag(M.diagonal())
    M*=np.array([[(1-2*p)**(u^v).bit_count() for v in Y] for u in Y])
    return abs(np.linalg.eigvalsh(M)).sum()/2

def inspect():
    count=0;worst=0.
    for n in range(1,4):
        es=list(combinations(range(n),2))
        for mask in range(1<<len(es)):
            A=graph(n,[pair for i,pair in enumerate(es) if mask>>i&1])
            @lru_cache(None)
            def fast(F,H,p):return diagonal(A,F,H,p)
            for s in range(1<<(4*n)):
                F=tuple(i for i in range(n) if s>>(4*i)&15==15)
                H=tuple(i for i in range(n) if s>>(4*i)&15==0)
                for p in [0,.07,.33,.5]:
                    diff=abs(fast(F,H,p)-direct(A,s,p));count+=1
                    worst=max(worst,diff)
                    assert diff<2e-12
    print('实体线逐个偏迹与逻辑位公式',count,'最大误差 %.3g'%worst)

def gap():
    # n≤10 枚举三色模式中 F 非空者，按模式构造上三角矩阵。n≤5 另遍历 2n 个一位参数。
    num=0;points=0
    for n in range(1,11):
        for cols in product('FHC',repeat=n):
            F=[i for i,x in enumerate(cols) if x=='F']
            H=[i for i,x in enumerate(cols) if x=='H']
            if not F:continue
            A=[sum(1<<j for j in range(i+1,n) if {cols[i],cols[j]}=={'F','H'}) for i in range(n)]
            # 在丙证明中，F 和 H 表示两个可见串、两个隐藏串分别有差异的位置。
            deg=0
            for i,j in zip([-1]+F,F+[n]):
                if any(i<k<j for k in H):deg+=1 if i<0 or j==n else 2
            assert deg==rank2(A)
            num+=1
            if n<=5:
                # 先对一位参数逐项计算字符平均，并与二元秩的表达比对。
                good=0
                for u in range(1<<n):
                    for v in range(1<<n):
                        sign=sum((A[i]&v).bit_count() for i in range(n) if u>>i&1)
                        good+=(-1)**sign;points+=1
                assert good*(1<<deg)==1<<(2*n)
    print('四符号相乘的三色模式',num,'直接代入相位种子',points)
    # 甲四的精确乘积。不展开空隙，独立算对所有 Z₂ 向量有几组核方程成立。
    count=0
    for n in range(1,7):
        for cols in product('FHC',repeat=n):
            F=[i for i,x in enumerate(cols) if x=='F']
            H=[i for i,x in enumerate(cols) if x=='H']
            if not F:continue
            for b in (0,1,2):
                rhs=Q(1)
                for i,j in zip([-1]+F,F+[n]):
                    h=sum(i<k<j for k in H);d=1 if i<0 or j==n else 2
                    rhs*=Q(1,2**h)+(1-Q(1,2**h))*Q(1,2**(b*d))
                # 将核指示写成关于任意 H 子集的字符平均，逐项由双线性秩求得。
                lhs=Q(0)
                for mask in range(1<<len(H)):
                    Z={j for k,j in enumerate(H) if mask>>k&1}
                    A=[sum(1<<j for j in range(i+1,n) if
                             i in F and j in Z or i in Z and j in F) for i in range(n)]
                    lhs+=Q(1,2**(b*rank2(A)+len(H)))
                assert lhs==rhs
                count+=1
    print('甲四空隙乘积有理数逐组一致',count)

def interval_def(s,k):
    n=len(s)
    return [(s[i:j].count('F')-s[i:j].count('H')-k*((i>0)+(j<n)),i,j)
            for i in range(n) for j in range(i+1,n+1)]

def delta(s,k):
    n=len(s)
    def score(m):
        return (sum({'F':1,'H':-1,'C':0}[c] for i,c in enumerate(s) if m>>i&1)-
                k*((m^(m>>1))&((1<<(n-1))-1)).bit_count())
    return max(score(m) for m in range(1<<n))

def matchings(F,H,k,n):
    def good(pairs):
        return all(sum((a<j)!=(b<j) for a,b in pairs)<=k for j in range(1,n))
    for m in range(min(len(F),len(H)),-1,-1):
        found=False
        for f in combinations(F,m):
            for h in permutations(H,m):
                pairs=tuple(zip(f,h))
                if good(pairs):found=True;yield pairs
        if found:return

def fixed():
    num=0;count=0;rebuilt=0;ncuts=0; noisy=0;busy=0
    for n in range(1,9):
        for s in product('FHC',repeat=n):
            F=[i for i,x in enumerate(s) if x=='F'];H=[i for i,x in enumerate(s) if x=='H']
            for b in range(4):
                gap=delta(s,b);num+=1
                plan=matchings(F,H,b,n)
                best=next(plan)
                assert len(best)+gap==len(F)
                if gap!=1:continue
                count+=1
                cand=[(s[i:j].count('F'),j-i,i,j) for d,i,j in interval_def(s,b) if d==1]
                mini=min(cand)
                for _,_,l,r in (c for c in cand if c[:2]==mini[:2]):
                    for pairs in [best,*plan]:
                        X=[i for i in F if l<=i<r]
                        Y=sorted(y for x,y in pairs if l<=x<r)
                        assert len(X)==len(Y)+1
                        new=[(x,y) for x,y in pairs if x not in X]+[(x,y) for i,y in enumerate(Y) for x in X[i:i+2]]
                        A=graph(n,new)
                        assert cut(A,F,H)==len(F)-1
                        assert all((A[y]&sum(1<<i for i in X)).bit_count()%2==0 for y in H)
                        for j in range(1,n):
                            ncuts+=1
                            assert cut(A,range(j),range(j,n))<=b
                            busy+=sum((x<j)!=(y<j) for x,y in new)>b
                        rebuilt+=1
                        if n<=6:
                            for p in (.02,.16,.35):
                                assert abs(diagonal(A,F,H,p)-.5*(1-2*p)**(4*len(X)))<2e-13
                                noisy+=1
    print('固定区域。输入',num,'δ=1',count,'最优配对与区间组合',rebuilt,'检验切口',ncuts,'超出边数而二元秩合规',busy,'有噪声复查',noisy)

def critical(lam,var=.125):
    total=0
    for j in range(100000):
        term=exp(-var*pi**2*(2*j+1)**2/(32*lam**2))/(2*j+1)
        total+=(-1)**j*term
        if term<1e-17:break
    return 1-total/pi

def limit():
    worst=0
    for B in range(0,25):
        N=2*B+1
        M=np.eye(N)*.5+(np.eye(N,k=1)+np.eye(N,k=-1))*.25
        M[0,0]+=.25
        t=(2*np.arange(N)+1)*pi/(2*N+1)
        for n in (1,2,3,4,6,8,16,32,64,128,256,512,1024,4096):
            direct=np.linalg.matrix_power(M,n)[B,:B+1].sum()
            alt=2/(2*N+1)*(np.cos(t/2)**(2*n)*np.cos((B+.5)*t)*np.sin((B+1)*t)/np.sin(t/2)).sum()
            worst=max(worst,abs(alt-direct))
    assert worst<2e-11
    print('350 组辅助游走矩阵幂与余弦和，最大误差 %.3g'%worst)
    for lam in (.1,.2,.25,.5):
        val=critical(lam)
        vals=[]
        for n in (10000,1000000,100000000):
            B=int(lam*sqrt(n)/.5);N=2*B+1
            t=(2*np.arange(N)+1)*pi/(2*N+1)
            m=2/(2*N+1)*(np.cos(t/2)**(2*n)*np.cos((B+.5)*t)*np.sin((B+1)*t)/np.sin(t/2)).sum()
            vals.append(1-m/2)
        print('λ=%.2f 极限 %.10f；辅助离散 n=10^4,10^6,10^8'% (lam,val),np.round(vals,10))
        assert abs(vals[-1]-val)<2e-4

if __name__=='__main__':
    inspect()
    gap()
    fixed()
    limit()
    print('OK')