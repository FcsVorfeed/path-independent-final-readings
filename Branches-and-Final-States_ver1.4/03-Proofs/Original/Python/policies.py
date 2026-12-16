"""Direct state exploration with optional neuron priorities. Standard library."""
from collections import Counter, deque
from itertools import product, combinations, permutations
from functools import lru_cache
from random import Random

class Net:
    def __init__(self,n,edges):
        self.n=n
        self.edges=tuple(edges)
        self.h=[None]*n
        self.h[0]=1
        queue=deque([0])
        while queue:
            v=queue.popleft()
            for a,b in self.edges:
                if v in (a,b):
                    w=a+b-v
                    if self.h[w] is None:
                        self.h[w]=self.h[v]+1
                        queue.append(w)
        self.arcs=[[] for _ in self.h]
        if None in self.h:return
        self.arcs[0].append((1,1<<len(self.edges)))
        for e,(a,b) in enumerate(self.edges):
            if self.h[a]==self.h[b]:continue
            v=a if self.h[a]>self.h[b] else b
            self.arcs[v].append(((1<<a)^(1<<b),1<<e))

    def explorer(self,mode):
        @lru_cache(None)
        def outcomes(lights):
            if not lights:return {0:1}
            ids=[v for v in range(self.n) if (lights>>v)&1]
            if mode=='first':
                ids=[min(ids,key=lambda i:(self.h[i],i))]
            elif mode=='last':
                ids=[min(ids,key=lambda i:(self.h[i],-i))]
            elif mode=='far':
                ids=[v for v in ids if self.h[v]==max(self.h[x] for x in ids)]
            elif mode=='near':
                ids=[v for v in ids if self.h[v]==min(self.h[x] for x in ids)]
            elif mode=='all':pass
            else:raise ValueError(mode)
            result={}
            for v in ids:
                for lamps,wire in self.arcs[v]:
                    for last,timebits in outcomes(lights^lamps).items():
                        goal=last^wire
                        result[goal]=result.get(goal,0)|(timebits<<1)
            return result
        return outcomes

def case(n,edges,stats):
    g=Net(n,edges)
    if None in g.h:return
    stats['graphs']+=1
    long,short,near,far,orig=map(g.explorer,['first','last','near','far','all'])
    for lamps in range(1<<n):
        t=sum(g.h[v] for v in range(n) if lamps>>v&1)
        want=orig(lamps)
        stats['starts']+=1
        stats['terminals']+=len(want)
        for f in (long,short,near):
            assert f(lamps)==dict.fromkeys(want,1<<t)
        high=far(lamps)
        assert high.keys()<=want.keys()
        if high.keys()!=want.keys():stats['far_excludes']+=1
        full_min=min((z&-z).bit_length()-1 for z in want.values())
        high_min=min((z&-z).bit_length()-1 for z in high.values())
        if high_min!=full_min:
            stats['far_misses_min']+=1
        assert max(z.bit_length()-1 for z in high.values())<=n

def gadget(q,teams,parallel):
    # Build input vertices last, so natural ascending and descending orders at ties differ.
    edges=[]
    changes={}
    count=1
    zs=[]
    for z in range(q):
        u=count
        count+=1
        zs.append(u)
        for j in range(2):
            if parallel:b=0
            else:
                b=count
                count+=1
                edges.append((b,0))
            changes[len(edges)]=1
            edges.append((u,b))
    start=count+len(teams)
    for x,y,z in teams:
        v=count
        count+=1
        changes[len(edges)]=0
        edges.extend([(v,zs[z]),(v,start+x),(v,start+q+y)])
    n=start+2*q
    lamps=((1<<(2*q))-1)<<start
    mask=sum(1<<bit for bit in changes)
    goal=sum(val<<bit for bit,val in changes.items())
    return Net(n,edges),lamps,mask,goal

def matchings(q,teams):
    """All perfect teams by pairing each ordered X-index with permutations of Y and Z."""
    allowed=set(teams)
    ans=set()
    for ys in permutations(range(q)):
        for zs in permutations(range(q)):
            matching=frozenset((x,ys[x],zs[x]) for x in range(q))
            if matching <= allowed:
                ans.add(matching)
    return ans

def signatures(q,teams,g,lamps):
    """Reconstruct the meaning of actual wire IDs by inspecting their endpoints.
    For each triple the two bits point to its X and Y vertices. The common
    bit vector accounts for every z branch and its private relay when present.
    The target outlet and all triple-to-z wires remain positive.
    """
    full=(1<<g.n)-1
    assert lamps&full==lamps and lamps.bit_count()==2*q
    triple_height=max(g.h)-1
    team_nodes=[v for v,h in enumerate(g.h) if h==triple_height]
    assert len(team_nodes)==len(teams)
    x_and_y=[v for v in range(g.n) if (lamps>>v)&1]
    labels=dict(zip(team_nodes,teams))
    numbered={t:0 for t in teams}
    common=0
    for j,(a,b) in enumerate(g.edges):
        if g.h[a]<g.h[b]:a,b=b,a
        if (lamps>>a)&1:
            t=labels[b]
            x,y,_=t
            assert a in (x_and_y[x],x_and_y[q+y])
            numbered[t]|=1<<j
        elif a not in labels:
            common|=1<<j
    assert common.bit_count()==2*q*(max(g.h)-3)
    assert all(bits.bit_count()==2 for bits in numbered.values())
    return common,numbered

def check_instance(q,teams,stats):
    assert len(teams)==len(set(teams))
    assert all({t[j] for t in teams}==set(range(q)) for j in (0,1))
    perfect=matchings(q,teams)
    stats['lists']+=1
    stats['yes_lists']+=int(bool(perfect))
    stats['multi_solution_lists']+=int(len(perfect)>1)
    stats['perfect_matchings']+=len(perfect)
    for parallel in [False,True]:
        g,lamps,mask,want=gadget(q,teams,parallel)
        h=4 if parallel else 5
        assert max(g.h)==h
        full=sum(g.h[v] for v in range(g.n) if lamps>>v&1)
        assert full==2*q*h
        common,numbered=signatures(q,teams,g,lamps)
        def encode(matching):
            return common | sum(numbered[t] for t in matching)
        def decode(wires):
            chosen=set()
            for t,pair in numbered.items():
                assert (wires&pair) in (0,pair)
                if wires&pair:chosen.add(t)
            return frozenset(chosen)
        def read(strategy):
            f=g.explorer(strategy)
            result=f(lamps)
            f.cache_clear()
            return result
        all_targets=read('all')
        satisfying={z:span for z,span in all_targets.items() if z&mask==want}
        assert {encode(m) for m in perfect}==set(satisfying)
        assert {decode(z) for z in satisfying}==perfect
        for m in perfect:assert decode(encode(m))==m
        for z in satisfying:assert encode(decode(z))==z
        assert len(satisfying)==len(perfect)
        assert all(bits==sum(1<<i for i in range(2*q*(h-1),full+1,2))
                   for bits in satisfying.values())
        for strategy in ('first','last'):
            fixed=read(strategy)
            assert fixed==dict.fromkeys(all_targets,1<<full)
        assert not any(z&mask==want for z in read('far'))
        stats['networks']+=1
        stats['reachable_terminal_targets']+=len(all_targets)
        stats['pin_satisfying_terminal_targets']+=len(satisfying)

def gadgets2():
    stats=Counter()
    q=2
    candidates=list(product(range(q),repeat=3))
    for subset in product([0,1],repeat=len(candidates)):
        teams=[t for t,b in zip(candidates,subset) if b]
        if any(len({t[j] for t in teams})<q for j in (0,1)):continue
        check_instance(q,teams,stats)
    return stats

def gadgets3():
    stats=Counter()
    q=3
    candidates=list(product(range(q),repeat=3))
    # All 6*27 lists of size three covering X and Y.
    for ys in permutations(range(q)):
        for zs in product(range(q),repeat=q):
            check_instance(q,[(x,ys[x],zs[x]) for x in range(q)],stats)
    # For each size, choose 16 distinct sparse lists, each covering X and Y.
    rng=Random(63731)
    for size in range(4,9):
        sampled=set()
        while len(sampled)<16:
            teams=tuple(sorted(rng.sample(candidates,size)))
            if all(len({t[j] for t in teams})==q for j in (0,1)):
                sampled.add(teams)
        for teams in sorted(sampled):
            check_instance(q,teams,stats)
    return stats

def main():
    simple=Counter()
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for active in product([0,1],repeat=len(pairs)):
            case(n,[e for e,ok in zip(pairs,active) if ok],simple)
    print('simple n<=5',dict(simple),flush=True)
    multi=Counter()
    for n in range(2,5):
        pairs=list(combinations(range(n),2))
        for counts in product([0,1,2],repeat=len(pairs)):
            if 2 in counts:
                case(n,[e for e,m in zip(pairs,counts) for _ in range(m)],multi)
    print('multi n<=4',dict(multi),flush=True)
    print('all 3DM q=2',dict(gadgets2()),flush=True)
    print('sample 3DM q=3',dict(gadgets3()),flush=True)
    g=Net(7,[(6,5),(5,3),(5,4),(3,1),(4,2),(1,0),(2,0)])
    for policy in ('all','first','far'):
        print(policy,[(wire,[j for j in range(b.bit_length()) if b>>j&1])
                     for wire,b in g.explorer(policy)(120).items()])

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Use Python without -O.")
    main()
