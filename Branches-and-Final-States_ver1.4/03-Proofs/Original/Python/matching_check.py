"""Partial sign reachability vs. three-dimensional matching.

No SAT/optimization library.  Three independent decisions in the tiny cases:
 (1) permutation search for the matching, (2) state graph exploration,
 (3) static solvability over GF(2).  We also check constructive witnesses
 by replay of the actual wires, and compare full targets to network flow.
"""
from collections import deque
from itertools import product, permutations
from random import Random
from route_flow import Machine


def covered(q, triples):
    return all({t[j] for t in triples}==set(range(q)) for j in range(3))


def matching(q, triples):
    allowed = set(triples)
    for ys in permutations(range(q)):
        for zs in permutations(range(q)):
            choice = list(zip(range(q),ys,zs))
            if all(t in allowed for t in choice):
                return choice
    return None


# Order: X, Y, triples, Z, two private relays per Z, common port.
def build(q, triples):
    assert q>0 and covered(q,triples)
    count=len(triples)
    z0=2*q+count
    port=z0+3*q
    edges=[]
    forced_positive=0
    forced_negative=0
    for i,(x,y,z) in enumerate(triples):
        node=2*q+i
        edges.extend([(x,node),(q+y,node),(node,z0+z)])
        forced_positive |= 1 << (3*i+2)
    for z in range(q):
        for side in [0,1]:
            relay=z0+q+2*z+side
            forced_negative |= 1 << len(edges)
            edges.extend([(z0+z,relay),(relay,port)])
    net=Machine(port+1,edges,port)
    assert net.h==(5,)*(2*q)+(4,)*count+(3,)*q+(2,)*(2*q)+(1,)
    assert net.m==3*count+4*q and len(set(edges))==net.m and not net.frozen
    inputs=(1<<(2*q))-1
    return net,inputs,forced_positive,forced_negative


def explore(net,inputs,pos,neg):
    # Project ONLY uninspected edge bits away. Lit nodes plus inspected signs
    # determine every enabled action and its successor. Every abstract sequence
    # can therefore be replayed; no conservation/reduction assumption is used.
    by_vertex=[[] for _ in range(net.n)]
    for e,u,_ in net.active:
        by_vertex[u].append((net.columns[e],(1<<e)&(pos|neg)))
    todo=deque([(inputs,0)])
    seen={(inputs,0)}
    win=False
    lose=False
    prefix=False
    while todo:
        d,pins=todo.popleft()
        prefix |= pins==neg
        if not d:
            win |= pins==neg
            lose |= pins!=neg
        pending=d
        while pending:
            v=(pending & -pending).bit_length()-1
            pending ^= 1<<v
            for dd,p in by_vertex[v]:
                state=(d^dd,pins^p)
                if state not in seen:
                    seen.add(state)
                    todo.append(state)
    return win,lose,prefix,len(seen)


def static(net,inputs,pos,neg):
    # Eliminate the unrestricted wire values from the incidence equations.
    span={}
    for j,col in enumerate(net.columns):
        if ((pos|neg)>>j)&1:
            continue
        while col:
            pivot=col.bit_length()-1
            if pivot not in span:
                span[pivot]=col
                break
            col ^= span[pivot]
    rhs=net.bad(inputs,neg)
    for i in reversed(range(net.n)):
        if (rhs>>i)&1 and i in span:
            rhs ^= span[i]
    return rhs==0


def replay(q,triples,choice,spec):
    net,inputs,pos,neg=spec
    s=0
    steps=0
    for t in choice:
        x,y,z=t
        i=triples.index(t)
        for side in [0,1]:
            zedge=3*len(triples)+4*z+2*side
            for wire in [3*i+side,3*i+2,zedge,zedge+1]:
                u,v=net.edges[wire]
                assert net.h[u]>net.h[v] and (net.bad(inputs,s)>>u)&1
                s ^= 1<<wire
                steps += 1
    assert (s&(neg|pos))==neg and not net.bad(inputs,s) and steps==8*q
    ans=net.solve(inputs,0,s)
    net.verify(inputs,0,s,ans)
    assert len(ans.trace)==8*q and ans.longest==10*q
    return s


def cases(q):
    triples=list(product(range(q),repeat=3))
    for mask in range(1<<len(triples)):
        t=[v for j,v in enumerate(triples) if (mask>>j)&1]
        if covered(q,t):
            yield t


def parity_pattern():
    t=[(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
    spec=build(2,t)
    net,inputs,pos,neg=spec
    assert matching(2,t) is None and static(*spec) and explore(*spec)[:3]==(False,True,False)
    # Fully specified static witness. Both selected triples point at Z0.
    fake=(3<<0)|(3<<9)|sum(1<<j for j in range(12,20))
    assert fake&(pos|neg)==neg and not net.bad(inputs,fake)
    a=net.solve(inputs,0,fake)
    net.verify(inputs,0,fake,a)
    assert a.trace is None
    for variant in [t[:-1]+[(1,1,1)], t+[(1,1,1)]]:
        spec=build(2,variant)
        replay(2,variant,matching(2,variant),spec)
        assert explore(*spec)[:3]==(True,True,True)
    print("000,011,101,110: static YES, dynamic NO; replace 110 with 111 or add 111: YES; both answers to the partial predicate")


def all_tiny():
    for q in [1,2]:
        size=success=static_only=visited=0
        for t in cases(q):
            spec=build(q,t)
            choice=matching(q,t)
            win,lose,prefix,states=explore(*spec)
            easy=static(*spec)
            assert win==(choice is not None)==prefix and lose and (not win or easy)
            if win:
                replay(q,t,choice,spec)
            size+=1
            visited+=states
            success+=win
            static_only+=easy and not win
        print(f"q={q} covered triple sets={size}, matching=yes {success}, static only={static_only}, projected states={visited}")
        if q==2:
            assert size==193 and success==175 and static_only==18


def larger():
    rng=Random(89637)
    wins=0
    attempts=0
    for q in range(3,7):
        full=list(product(range(q),repeat=3))
        for _ in range(6):
            t=rng.sample(full,min(4*q,len(full)))
            if not covered(q,t):
                continue
            spec=build(q,t)
            solution=matching(q,t)
            attempts+=1
            if solution:
                replay(q,t,solution,spec)
                wins+=1
    print(f"seeded q=3..6: {attempts} covered, {wins} positive witnesses replayed (not exhaustive)")


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O")
    parity_pattern()
    all_tiny()
    larger()
