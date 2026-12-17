"""额外边界核验。直接计算每个偶度候选的连通性和弦，及单灯有向分路。"""
from collections import Counter
from itertools import combinations
from random import Random
from collision import Network,bits,basis,subspace
from test_collision import direct
if not __debug__:raise RuntimeError('请勿关闭断言')

def induced(g,S):
    cyc=[]
    for x in subspace(basis(g.edges,S)):
        adj={}
        for j in bits(x):
            u,v=g.edges[j]
            adj.setdefault(u,[]).append(v)
            adj.setdefault(v,[]).append(u)
        if any(len(row)!=2 for row in adj.values()):continue
        reach={next(iter(adj))}
        for _ in range(len(adj)):
            reach|={w for v in reach for w in adj[v]}
        if reach!=set(adj):continue
        if any(g.edges[j][0] in reach and g.edges[j][1] in reach for j in bits(S^x)):continue
        cyc.append(x)
    return cyc

def unique(g,cyc):
    seen=set()
    for x in cyc:
        edges={}
        for j in bits(x):
            for v in g.edges[j]:edges.setdefault(v,[]).append(j)
        for p in edges.values():
            if tuple(p) in seen:return False
            seen.add(tuple(p))
    return True

def fork(g,S):
    possible={*g.lights}
    for u in g.order[::-1]:
        if u in possible:possible.update(v for v,_ in g.down[u])
    for start in possible:
        ways=[0]*g.n;ways[start]=1
        for u in g.order[::-1]:
            for v,j in g.down[u]:
                if S>>j&1:
                    ways[v]+=ways[u]
                    if ways[v]>1:return True
    return False

if __name__=='__main__':
    rng=Random(34876)
    counts=Counter()
    for n in range(3,10):
        for _ in range(60):
            E=[(j,rng.randrange(j)) for j in range(1,n)]
            more=[(j,i) for i,j in combinations(range(n),2) if (j,i) not in E]
            E+=rng.sample(more,rng.randint(0,min(len(more),6)))
            for lamps in ([rng.randrange(1,n)],list(range(1,n))):
                g=Network(n,E,lamps)
                T,_=direct(n,E,lamps,0)
                diff={x^y for x in T for y in T}
                for S in [g.A]+[rng.getrandbits(len(E))&g.A for i in range(6)]:
                    C=induced(g,S)
                    W=g.chordless_list(S)
                    assert (W is not None)==unique(g,C)
                    if W is not None:assert set(W)==set(C)
                    else:counts['有相邻边对属于多个无弦圈']+=1
                    shortest=min((x.bit_count() for x in diff if x and not x&~S),default=0)
                    assert shortest==min((x.bit_count() for x in C if x in diff),default=0)
                    counts['无弦圈清单与回退']+=1
                    if len(lamps)==1:
                        assert bool(shortest)==fork(g,S)
                        counts['单灯分路']+=1
    print('3–9 点，种子 34876，区域可重复',dict(counts))
    print('OK')
