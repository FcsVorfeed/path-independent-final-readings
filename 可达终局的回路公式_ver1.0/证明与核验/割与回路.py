"""单出口下降图，0 是 D。枚举时边下标、节点编号均从 0 开始。
只需 Python 标准库。本文件的匹配用小规模子集 DP，也可换成一般图最大匹配。
图的输入为高度严格下降一层的边。未激活的边会由检查程序自行排除。
"""
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
from random import Random

if not __debug__:raise RuntimeError('请不要禁用断言')

def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a

def subs(x):
    i=x
    while True:
        yield i
        if not i:break
        i=(i-1)&x

def run(n,edges,lights):
    """直接做动作。允许中途相消和推迟操作出口。返回不同终局翻转表，含出口位。"""
    moves=[[] for _ in range(n)]
    for j,(u,v) in enumerate(edges):
        moves[u].append((1<<j,(1<<u)|(1<<v)))
    moves[0].append((1<<len(edges),1))
    t=set()
    seen=set()
    todo=[(lights,0)]
    while todo:
        state=todo.pop()
        if state in seen:continue
        seen.add(state)
        b,y=state
        if not b:t.add(y)
        for u in bits(b):
            for e,c in moves[u]:todo.append((b^c,y^e))
    return t

def geometry(n,edges):
    # 仅允许编号沿下降路径减小，检查每根边确实跨一层。
    layers=[1]
    for u in range(1,n):
        h={layers[v]+1 for a,v in edges if a==u}
        assert len(h)==1
        layers.append(h.pop())
    incoming=[0]*n
    outgoing=[0]*n
    mask=[0]*n
    below=[1<<i for i in range(n)]
    for a,(i,j) in enumerate(edges):
        assert i>j
        outgoing[i]|=1<<a
        incoming[j]|=1<<a
        mask[i]|=1<<j
        mask[j]|=1<<i
    for i in range(n):
        for a in bits(outgoing[i]):below[i]|=below[edges[a][1]]
    # 直接按节点偶度求圈空间。
    cycles={x for x in range(1<<len(edges))
            if all(not ((x&(incoming[i]|outgoing[i])).bit_count()%2) for i in range(n))}
    return layers,incoming,outgoing,mask,below,cycles

def basis(cycles):
    b=[];span={0}
    for z in sorted(cycles):
        if z in span:continue
        b.append(z)
        span|={z^x for x in span}
    assert span==cycles
    return b

def matching(ad):
    @lru_cache(None)
    def opt(pool):
        if not pool:return 0
        i=next(bits(pool));rest=pool^(1<<i)
        res=opt(rest)
        for j in bits(ad[i]&rest):res=max(res,1+opt(rest^(1<<j)))
        return res
    return opt((1<<len(ad))-1)

def maxcut(choices,cut,B,allow_pairs=True):
    """只依赖每盏灯能用的跨界线 choices，和指定圈在这批线上的限制 B。"""
    q=len(choices)
    targets=list(bits(cut^B))
    adj=[0]*(q+len(targets))
    def add(i,j):
        adj[i]|=1<<j
        adj[j]|=1<<i
    for i,gi in enumerate(choices):
        if allow_pairs:
            for j in range(i):
                if choices[j]&gi:add(i,j)
        for j,e in enumerate(targets,q):
            if gi>>e&1:add(i,j)
    return B.bit_count()-q+2*matching(adj)

def shallow(edges,lights,geom,A,c):
    # 第4层的非零翻转必须对整个一选一行封闭。简单图第3层或多重图第2层逐行判定。
    h,ins,outs,_,_,_=geom
    par=len(edges)>len(set(edges))
    row=2 if par else 3
    assert max(h)<=row+1
    for u in range(len(h)):
        if h[u]==row+1 and (outs[u]&c) and outs[u].bit_count()!=2:return False
    for u in range(len(h)):
        if h[u]!=row or not (outs[u]&A):continue
        parents={edges[a][0] for a in bits(ins[u]&A)}
        forced=sum(1 for v in parents if not outs[v]&~ins[u])
        f=((lights>>u)&1)+forced
        changes=bool(outs[u]&c) or any((outs[v]&c) and (outs[v]&~ins[u]) for v in parents)
        if changes and outs[u].bit_count()>f+1:return False
    return True

def verify(n,edges,L,geom,stats,regions=False):
    h,ins,outs,neighbors,below,cycles=geom
    T=run(n,edges,L)
    active=1
    for v in bits(L):active|=below[v]
    A=sum(outs[v] for v in bits(active))
    C={c for c in cycles if not c&~A}
    F={next(iter(T))^c for c in C}
    assert T<=F
    cand=F.copy()
    stable={c for c in C if all((z^c) in T for z in T)}
    check={c:True for c in C}
    full=True
    for u in subs(active&~1):
        if not u:continue
        if any(u>>b&1 and not (u>>a&1) for j,(a,b) in enumerate(edges) if A>>j&1):continue
        seen=u&-u
        while True:
            recent=seen
            for a in bits(seen):seen|=neighbors[a]&u
            if seen==recent:break
        if seen!=u:continue
        cut=sum(outs[a]&~sum(ins[b] for b in bits(u)) for a in bits(u))
        supply=(u&L).bit_count()
        assert cut and supply
        crossing=[sum(1<<j for j in bits(cut) if below[v]>>edges[j][0]&1) for v in bits(L&u)]
        assert all(crossing)
        if cut.bit_count()>supply+1:full=False
        cand={y for y in cand if (y&cut).bit_count()<=supply}
        # 每个割的实际最大值直接在 T 上取，与匹配公式逐项对照。
        odd={t&cut for t in T}
        for B in {c&cut for c in C}:
            actual=max((y^B).bit_count() for y in odd)
            formula=maxcut(crossing,cut,B)
            assert formula==actual,(edges,L,u,B,crossing,formula,actual)
            if formula>supply:
                for c in C:
                    if c&cut==B:check[c]=False
            stats['割与翻转对照']+=1
        stats['上游连通割']+=1
    assert cand==T and full==(T==F)
    assert stable=={c for c in C if check[c]}
    par=len(edges)>len(set(edges))
    if max(h)<=4-int(par):
        for c in C:
            assert (c in stable)==shallow(edges,L,geom,A,c),(edges,L,c,T)
            stats['浅层翻转']+=1
    stats['起点']+=1
    stats['可达表']+=len(T)
    if not full:stats['全图不足']+=1
    if regions:
        for S in subs(A):
            cs={c for c in C if c&S==c}
            R=len({t&~S for t in T})
            closed=all(z in stable for z in basis(cs))
            assert closed==(R*len(cs)==len(T))
            if closed and not full and len(cs)>1:stats['局部满而全图不满']+=1
            stats['区域']+=1
            if len(cs)==2:stats['单圈区域']+=1

def gen(n,parallel):
    pairs=list(combinations(range(n),2))
    for counts in product(range(2+int(parallel)),repeat=len(pairs)):
        if parallel and 2 not in counts:continue
        z=[(i,j) for (i,j),m in zip(pairs,counts) if m]
        h=[1]+[0]*(n-1)
        for k in range(1,n):
            for i,j in z:
                if h[i]==k and not h[j]:h[j]=k+1
                if h[j]==k and not h[i]:h[i]=k+1
        if not all(h):continue
        order=sorted(range(n),key=h.__getitem__)
        # 同层线从不翻转，按原图统计，但删去后再检验。所有灯位仍全部枚举。
        yield [(max(order.index(i),order.index(j)),min(order.index(i),order.index(j)))
               for (i,j),m in zip(pairs,counts) if h[i]!=h[j] for _ in range(m)]

def main():
    for par in [False,True]:
        st=Counter()
        for n in range(1,5 if par else 6):
            for edges in gen(n,par):
                g=geometry(n,edges)
                st['图']+=1
                for L in range(1<<n):verify(n,edges,L,g,st,True)
        print('含平行线' if par else '简单图',dict(st),flush=True)
    # 定向补充非平凡的深层和宽层实例。含 4 层简单图、3 层多重图的专门压力测试。
    for ht,pm in [(4,False),(3,True),(5,False),(6,False)]:
        rnd=Random(105+ht)
        st=Counter()
        for _ in range(125):
            parts=[[0]]
            for i in range(ht-1):
                idx=parts[-1][-1]+1
                parts.append(list(range(idx,idx+rnd.randint(1,3 if ht<=4 else 2))))
            n=parts[-1][-1]+1
            edges=[]
            for j in range(ht-1):
                for u in parts[j+1]:
                    edges.extend((u,v) for v in rnd.sample(parts[j],rnd.randint(1,len(parts[j]))))
            if pm:edges.append(rnd.choice(edges))
            # 保留每点至少一条下降线。大图每例限制在 13 根内线内，便于穷举观察子集。
            while len(edges)>13:
                j=next(j for j,(x,_) in enumerate(edges) if sum(a==x for a,_ in edges)>1)
                del edges[j]
            g=geometry(n,edges)
            st['图']+=1
            for L in set([rnd.randrange(1<<(n-1),1<<n) for _ in range(6)]+[(1<<n)-1,1<<(n-1)]):
                verify(n,edges,L,g,st,True)
        print(ht,'层，含平行线' if pm else '层，简单',dict(st),flush=True)
    print('OK')
if __name__=='__main__':main()
