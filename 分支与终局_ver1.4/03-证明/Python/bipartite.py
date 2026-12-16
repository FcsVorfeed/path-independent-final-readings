"""Exact verification of the bipartite-perfect-matching / three-layer bijection.

Uses standard Python only. No outside files. The source is a q by q 0/1 matrix,
q >= 1. The network has D at level 1 and q vertices Y at level 2, each with
an edge to D. The q initially lit vertices X are at level 3. The edge x--y
is present exactly for matrix entries 1. All mutable wires start positive.
Pin all y--D wires negative. The outlet is not pinned. This file counts terminal
sign assignments, not orders, trajectories or certificates. An empty row gives
a zero permanent immediately; to produce a graph in that case we output one
fixed connected three-layer NO instance with q=2 and both X adjacent only to Y0.
"""
from itertools import permutations
from collections import Counter
from functools import lru_cache
from random import Random

def solve_matrix(rows, stats):
    q=len(rows)
    assert q>=1 and all(0<=r<(1<<q) for r in rows)
    permutations_ok={ys for ys in permutations(range(q)) if
                     all(rows[x] & (1<<y) for x,y in enumerate(ys))}
    stats['matrices']+=1
    stats['perfect_matchings']+=len(permutations_ok)
    if permutations_ok:
        stats['yes_matrices']+=1
    if 0 in rows:
        assert not permutations_ok
        stats['empty_row_to_fixed_no']+=1
        rows=(1,1)
        q=len(rows)
    # D=0, Y=1..q, X=q+1..2q. The first q edges are exactly the pinned ones.
    edges=[(1+y,0) for y in range(q)]
    allowed={}
    for x, row in enumerate(rows):
        for y in range(q):
            if row>>y & 1:
                allowed[x,y]=1<<len(edges)
                edges.append((1+q+x,1+y))
    port=1<<len(edges)
    full=(1<<q)-1
    init=full<<(1+q)
    assert all(rows)
    down=[[] for _ in range(1+2*q)]
    down[0].append((1, port))
    for j,(u,v) in enumerate(edges):
        down[u].append(((1<<u)|(1<<v),1<<j))
    assert all(down)
    def possible(priority):
        # Cache by the complete visible lamp vector. A suffix records every
        # possible wire-flip parity vector. No flow or matching lemma is used.
        @lru_cache(None)
        def visit(lamps):
            if not lamps:
                return {0}
            ans=set()
            for v in range(1+2*q):
                if lamps>>v&1:
                    for dl,df in down[v]:
                        ans.update(df^w for w in visit(lamps^dl))
                    if priority:break
            return ans
        output=visit(init)
        visit.cache_clear()
        return output
    attainable=possible(False)
    assert possible(True)==attainable
    satisfying={w for w in attainable if (w&full)==full}
    def encode(perm):
        return full | ((q%2)*port) | sum(allowed[x,y] for x,y in enumerate(perm))
    def decode(w):
        ys=[]
        for x in range(q):
            y,=[k for (a,k),bit in allowed.items() if a==x and bit&w]
            ys.append(y)
        return tuple(ys)
    assert set(map(encode,permutations_ok))==satisfying
    assert set(map(decode,satisfying))==permutations_ok
    assert all(decode(encode(m))==m for m in permutations_ok)
    assert all(encode(decode(s))==s for s in satisfying)
    assert len(satisfying)==len(permutations_ok)
    stats['pin_satisfying_terminal_targets']+=len(satisfying)
    stats['all_terminal_targets']+=len(attainable)

def main():
    grand=Counter()
    for q in (1,2,3,4):
        stats=Counter()
        if q<=3:
            instances=range(1<<(q*q))
        else:
            rng=Random(18481)
            instances=sorted(set(rng.sample(range(1<<(q*q)),128))|
                             {0, (1<<(q*q))-1, sum(1<<(i*q+i) for i in range(q))})
        for word in instances:
            rows=tuple((word>>(q*i))&((1<<q)-1) for i in range(q))
            solve_matrix(rows,stats)
        print('q',q,dict(stats))
        grand.update(stats)
    print('total',dict(grand))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run Python without -O')
    main()
