"""Independent counted-plan audit. Python 3.11+, no local modules.

Vertices 0..n-1, exit 0. All mutable signs start positive WLOG, as actions
depend only on current lamp bits and target signs can be XOR-translated.
Two independently generated sets are compared, retaining *all multiplicities*,
including the outlet multiplicity and all nonterminal prefixes.
"""
from itertools import combinations, product
from collections import Counter, defaultdict
from random import Random

def distances(n, edges):
    d=[n+1]*n
    d[0]=1
    for i in range(n):
        for a,b in edges:
            d[a]=min(d[a],d[b]+1)
            d[b]=min(d[b],d[a]+1)
    return d

def compositions(k, cap):
    if k==0:
        yield ()
        return
    for z in range(cap+1):
        for tail in compositions(k-1,cap-z):
            yield (z,)+tail

def execute_all(n, edges, h, start):
    """Traverse the operational semantics of the network. Recompute signs and lamps."""
    inc=[sum(1<<j for j,e in enumerate(edges) if v in e) for v in range(n)]
    inc[0] |= 1<<len(edges)
    zs=(0,)*(len(edges)+1)
    seen={zs}
    stack=[(zs,0)]
    grouped=defaultdict(set)
    while stack:
        counts,wire=stack.pop()
        lamps = start ^ sum(((wire&col).bit_count()%2)<<i for i,col in enumerate(inc))
        grouped[(wire,lamps)].add(sum(counts))
        for v in range(n):
            if not (lamps>>v)&1:
                continue
            movements=[len(edges)] if v==0 else [j for j,(a,b) in enumerate(edges)
                                             if (v==a and h[b]<h[a]) or (v==b and h[a]<h[b])]
            for j in movements:
                ncounts=counts[:j]+(counts[j]+1,)+counts[j+1:]
                if ncounts not in seen:
                    seen.add(ncounts)
                    stack.append((ncounts,wire^(1<<j)))
    return seen,grouped

def greedy_replay(n, arcs, h, start, counts):
    todo=list(counts)
    state=start
    for _ in range(sum(counts)):
        # height first, then largest edge ID
        avail=[(h[v],-j,v,w) for j,v,w in arcs if todo[j] and (state>>v)&1]
        if not avail:
            raise RuntimeError(('stuck',n,arcs,h,start,counts,todo,state))
        _,negj,v,w=min(avail)
        todo[-negj]-=1
        state^=1<<v
        if w>=0:state^=1<<w
    return state

def enumerate_balanced(n, size, arcs, h, start):
    """Allocate available counts at each vertex in reverse topological order."""
    order=sorted(range(n),key=h.__getitem__,reverse=True)
    counts=[0]*size
    supply=[(start>>v)&1 for v in range(n)]
    down=[[(j,w) for j,x,w in arcs if x==v] for v in range(n)]
    def visit(i, final, loss):
        if i==n:
            yield tuple(counts),final,loss
        else:
            v=order[i]
            a=down[v]
            for xs in compositions(len(a),supply[v]):
                left=supply[v]-sum(xs)
                for (j,w),x in zip(a,xs):
                    counts[j]=x
                    if w>=0:supply[w]+=x
                yield from visit(i+1,final|((left%2)<<v),loss+h[v]*(left//2))
                for (j,w),x in zip(a,xs):
                    if w>=0:supply[w]-=x
    yield from visit(0,0,0)

def run_case(n,edges,starts,stats):
    h=distances(n,edges)
    if max(h)>n:return
    stats['graphs']+=1
    arcs=[(j,a,b) if h[a]>h[b] else (j,b,a) for j,(a,b) in enumerate(edges) if h[a]!=h[b]]
    arcs.append((len(edges),0,-1))
    phi=lambda l:sum(z for j,z in enumerate(h) if (l>>j)&1)
    for start in starts:
        stats['starts']+=1
        actual,grouped=execute_all(n,edges,h,start)
        plans=set()
        for counts,end,loss in enumerate_balanced(n,len(edges)+1,arcs,h,start):
            assert phi(start)-phi(end)==sum(counts)+2*loss,(start,counts,end,loss,h)
            assert greedy_replay(n,arcs,h,start,counts)==end
            plans.add(counts)
            stats['nonterminal_plans' if end else 'terminal_plans']+=1
            stats['plans']+=1
        if actual!=plans:
            raise RuntimeError((n,edges,start,actual^plans))
        for (goal,end),span in grouped.items():
            assert span==set(range(min(span),phi(start)-phi(end)+1,2)),(n,edges,start,goal,end,span)
            stats['targets']+=1
            stats['nonterminal_targets' if end else 'terminal_targets']+=1
            if len(span)>1:stats['multiple_lengths']+=1
            if min(span)>goal.bit_count():stats['repeats_needed']+=1
        assert max(max(span) for (goal,end),span in grouped.items() if not end)==phi(start)
        assert phi(start)<=n*(n+1)//2

def main():
    simple=Counter()
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for active in product([0,1],repeat=len(pairs)):
            run_case(n,[e for e,ok in zip(pairs,active) if ok], range(1<<n),simple)
    print("simple n <= 5, outlet fixed",dict(simple),flush=True)
    multi=Counter()
    for n in range(2,5):
        pairs=list(combinations(range(n),2))
        for multiplicities in product([0,1,2],repeat=len(pairs)):
            if 2 not in multiplicities:continue
            run_case(n,[e for e,count in zip(pairs,multiplicities) for _ in range(count)],range(1<<n),multi)
    print("multi n <= 4, <=2 edges per pair, at least one double",dict(multi),flush=True)
    large=Counter()
    rng=Random(304281)
    for n in range(5,9):
        for _ in range(15):
            edges=[(rng.randrange(i),i) for i in range(1,n)]
            edges+=rng.sample(list(combinations(range(n),2)),rng.randrange(4))
            run_case(n,edges,[rng.randrange(1<<n) for _ in range(4)],large)
    print("random",dict(large),flush=True)
    print("sum",dict(simple+multi+large),flush=True)
    # small examples: independent endpoint-length profile
    for label,n,edges,start in [
        ("chain",2,[(1,0)],3),
        ("diamond S=3 R=2 L=1",4,[(3,1),(3,2),(1,0),(2,0)],12),
        ("far first fails",7,[(6,5),(5,3),(5,4),(3,1),(4,2),(1,0),(2,0)],120),
        ("bridge",6,[(5,4),(4,3),(3,1),(1,0),(3,2),(2,0)],48)]:
        h=distances(n,edges)
        actual,grouped=execute_all(n,edges,h,start)
        print(label,'heights',h,'terminal targets',[(bin(goal),sorted(span)) for (goal,end),span in grouped.items() if not end])

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Use Python without -O.")
    main()
