"""不规定逐步频率，只要求实测全正。抽象 DAG 上分别求整数约束、割、循环流。
同阶不同点共用两个输出时，整数问题与真实装置未必等价。本脚本只比较三种数值算法。
"""
from itertools import product,combinations
from functools import lru_cache
from collections import deque
if not __debug__: raise RuntimeError("请勿使用 -O")

def cut(out):
    n=len(out); best=1
    incoming=[sum(1<<i for i in range(n) if out[i]>>j&1) for j in range(n)]
    ecount=[0]*(1<<n)
    for A in range(1,1<<n):
        k=A&-A
        ecount[A]=ecount[A^k]+incoming[k.bit_length()-1].bit_count()
    for A in range(1,1<<n):
        eligible=sum(1<<i for i in range(n) if A>>i&1 and out[i] and not out[i]&~A)
        B=eligible
        while True:
            lost=sum(row.bit_count() for i,row in enumerate(out) if B>>i&1)
            num=ecount[A]+(A&1)-lost
            den=(A^B).bit_count()
            assert den>0
            best=max(best,(num+den-1)//den)
            if not B:break
            B=(B-1)&eligible
    return best

def backtrack(out,m):
    n=len(out)
    if m<1:return False
    dest=[[j for j in range(n) if row>>j&1] for row in out]
    @lru_cache(None)
    def step(i,d):
        if i==n:return True
        assert d[i]>0
        if d[i]>m:return False
        if not dest[i]:return step(i+1,d)
        target=max(d[i],len(dest[i]))
        # 只需枚举最小出流和。多余流量可逐层截掉。为独立性同时允许多余的组合。
        for qty in product(*(range(1,min(d[i],m-d[j])+1) for j in dest[i])):
            if sum(qty)<target:continue
            new=list(d)
            for j,k in zip(dest[i],qty):new[j]+=k
            if step(i+1,tuple(new)):return True
        return False
    return step(0,(1,)+(0,)*(n-1))

def circulation(out,m):
    if m<1:return False
    n=len(out);q=2*n;source=q+1;sink=q+2
    cap=[[0]*(sink+1) for _ in range(sink+1)]
    demand=[0]*(q+1)
    def edge(x,y,lo,hi):
        cap[x][y]+=hi-lo;demand[x]-=lo;demand[y]+=lo
    inf=(sum(v.bit_count() for v in out)+n+1)*m
    edge(q,0,1,1)
    for i,r in enumerate(out):
        edge(i,i+n,0,m)
        if r:
            edge(q,i+n,0,inf)
            for j in range(n):
                if r>>j&1:edge(i+n,j,1,inf)
        else:edge(i+n,q,0,inf)
    for i,s in enumerate(demand):
        if s>0:cap[source][i]+=s
        elif s<0:cap[i][sink]-=s
    while True:
        prev={source:source}
        bfs=deque([source])
        while bfs and sink not in prev:
            i=bfs.popleft()
            for j,z in enumerate(cap[i]):
                if z>0 and j not in prev:
                    prev[j]=i;bfs.append(j)
        if sink not in prev:return sum(cap[source])==0
        v=sink
        while v!=source:
            u=prev[v]
            cap[u][v]-=1;cap[v][u]+=1;v=u

def small():
    count=0;sparse=0;big=0
    for n in range(1,7):
        for masks in product(*(range(1,1<<j) for j in range(1,n))):
            out=tuple(sum(1<<j for j,p in enumerate(masks,1) if p>>i&1) for i in range(n))
            count+=1
            sparse+=int(all((u&v).bit_count()<=1 for u,v in combinations(out,2)))
            k=cut(out)
            assert k<=max(1,sum(x.bit_count() for x in out))
            big=max(big,k)
            assert circulation(out,k) and not circulation(out,k-1)
            assert backtrack(out,k) and not backtrack(out,k-1)
    print('按拓扑序计数的根可达图',count,'其中父点交叠至多一处',sparse,'最大预算',big)
    print('逐个比对整数枚举、带下界循环流、所有割，验证最小维数可行、少一维不可行。')
    print('OK')
if __name__=='__main__':small()
