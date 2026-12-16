"""Exact quantum-vs-classical readout tests for the same parity network.

The coherent input is a uniform *amplitude*, not one fixed classical wire
assignment. Measurement of the syndrome is ideal, with no leakage. Both
corrections are translations chosen solely using the syndrome.
Only integer matrix numerators and rational probabilities are used.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from route_flow import Machine


def correction(net, d, reverse):
    mask = 0
    order = net.ordered if not reverse else tuple(reversed(net.ordered))
    while d:
        for j,u,_ in order:
            if (d>>u)&1:
                d ^= net.columns[j]
                mask ^= 1<<j
                break
        else:
            raise AssertionError("invalid syndrome")
    return mask


def corrected(net, b):
    # Directly construct the two output density matrices from the initial
    # equal superposition of all computational strings, including the port.
    fibres = defaultdict(list)
    for x in range(2<<net.m):
        fibres[net.bad(b,x)].append(x)
    solutions = sorted(fibres[0])
    assert len(fibres)==1<<net.n and len(solutions)==1<<(net.m+1-net.n)
    Q = 2<<net.m
    # Every non-zero input dyad has coefficient 1/Q. Only entries with
    # the same measured record survive the partial trace over the record.
    for reverse in [False,True]:
        A,B=Counter(),Counter()
        for d,words in fibres.items():
            mask=correction(net,d,reverse)
            assert sorted(w^mask for w in words)==solutions
            for x in words:
                for y in words:
                    A[x^mask,y^mask]+=1
                B[x^mask,x^mask]+=1
        assert sum(v for (x,y),v in A.items() if x==y)==sum(B.values())==Q
        assert len(A)==len(solutions)**2 and len(B)==len(solutions)
        assert set(A.values())==set(B.values())=={1<<net.n}
        assert all((x>>net.m)==b.bit_count()%2 for x in solutions)
        assert all((x,x) in A and (x,x) in B for x in solutions)
    return solutions


def cycle_rank(n,edges,seen):
    # Union-find includes isolated vertices. A parallel pair makes one cycle.
    parent=list(range(n))
    def root(a):
        while a != parent[a]:
            a=parent[a]
        return a
    k=0
    for i,(a,b) in enumerate(edges):
        if (seen>>i)&1:
            x,y=root(a),root(b)
            if x==y:
                k+=1
            else:
                parent[x]=y
    return k


def reduced(net,words,seen,x_test):
    # Trace out complement, including the lamp, in the computational basis.
    Q=len(words)
    k=cycle_rank(net.n,net.edges,seen)
    blocks=defaultdict(list)
    B=Counter()
    A=defaultdict(Counter)
    for x in words:
        blocks[x & ~seen].append(x & seen)
        B[x & seen]+=1
    for group in blocks.values():
        for i in group:
            for j in group:
                A[i][j]+=1
    assert set(A)==set(B) and sum(B.values())==Q
    assert all(A[i][i]==B[i] for i in A) and len(set(B.values()))==1
    # Establish the actual matrix blocks without using the cycle count.
    R=len(A)
    rank=0
    remaining=set(A)
    positive_mass=0
    while remaining:
        i=min(remaining)
        support=set(A[i])
        assert support<=remaining
        assert len(support)==1<<k and set(A[i].values())=={B[i]}
        assert all(A[j]==A[i] for j in support)
        # A-B on that support is b*(J-I)/Q: one positive eigenvalue
        # b*(size-1)/Q, with zero contribution for a singleton.
        rank+=1
        positive_mass+=B[i]*(len(support)-1)
        remaining-=support
    D=Fraction(positive_mass,Q)
    assert rank*(1<<k)==R and D==1-Fraction(1,1<<k)
    if x_test:
        # Brute-force product-X measurement, without assuming a cycle basis.
        # The total variation distance of those distributions reaches D.
        parity=lambda n: 1-2*(n.bit_count()&1)
        den=Q*(1<<seen.bit_count())
        tv=0
        total=0
        r=seen
        while True:
            pa=sum(weight*parity((x^y)&r) for x,row in A.items() for y,weight in row.items())
            assert pa >= 0
            total+=pa
            tv+=abs(pa-Q)
            if r==0:
                break
            r=(r-1)&seen
        assert total==den and Fraction(tv,2*den)==D
    return k,D


def counterexample():
    # The forbidden modification: use the detailed initial value of SL
    # (rather than only the syndrome) to choose a route.
    m=Machine(4,[(0,1),(0,2),(1,3),(2,3)],3)
    b=9
    words=corrected(m,b)
    assert words==[5,10]
    assert reduced(m,words,7,True)[1]==0
    assert reduced(m,words,15,True)[1]==Fraction(1,2)
    plus=0
    for x in range(32):
        s=x
        if m.bad(b,s)&1:
            s ^= (1 if s&1 else 2)
        s ^= correction(m,m.bad(b,s),False)
        assert s in words
        plus+=int(not (s&1))
    assert Fraction(plus,32)==Fraction(3,4)
    print("diamond: three wires D=0, full cycle D=1/2; detail-dependent route biases P(SL=+) to 3/4")


def tests():
    counterexample()
    graphs=sectors=cuts=0
    ranks=Counter()
    for n in range(1,5):
        possible=list(combinations(range(n),2))
        for mask in range(1<<len(possible)):
            edges=[e for i,e in enumerate(possible) if (mask>>i)&1]
            for port in range(n):
                try:
                    m=Machine(n,edges,port)
                except ValueError as ex:
                    if str(ex)=="Disconnected graph":
                        continue
                    raise
                graphs+=1
                for b in range(1<<n):
                    words=corrected(m,b)
                    sectors+=1
                    for seen in range(1<<m.m):
                        k,_=reduced(m,words,seen,True)
                        ranks[k]+=1
                        cuts+=1
    print("connected graph+port",graphs,"fixed inputs",sectors,"edge subsets across all cases",cuts)
    print("X-basis distance tested on every subset; cases by cycle rank",dict(sorted(ranks.items())))
    for n,edges in [(2,[(0,1)]*3),(5,[(0,1),(1,4),(0,2),(2,4),(0,3),(3,4)])]:
        net=Machine(n,edges,n-1)
        words=corrected(net,1)
        for seen in range(1<<net.m):
            reduced(net,words,seen,True)
        assert reduced(net,words,(1<<net.m)-1,True)[1]==Fraction(3,4)
    print("parallel and theta, both k=2: D=3/4, optimal equal-prior success=7/8")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    tests()
