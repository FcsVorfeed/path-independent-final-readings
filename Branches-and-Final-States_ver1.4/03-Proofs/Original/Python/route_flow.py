"""Exact reachability, shortest execution and certificates for the sign network.

Python 3.10+, no packages. Edge j has value 1 for a minus sign; bit m is
the exit. 'inputs' is the n-bit vector of local fixed input parities. No
heuristic search is used in solve(). The reference explorer only runs in tests.
"""
from collections import Counter, deque
from dataclasses import dataclass
from itertools import combinations
from random import Random
import sys


@dataclass(frozen=True)
class Answer:
    # wire IDs in the order they must be toggled
    trace: tuple[int, ...] | None
    longest: int | None
    obstruction: tuple[int, ...] = ()
    frozen: int | None = None
    # dual vertex potentials certify min cost in the residual graph
    dual: tuple[int, ...] = ()


class Machine:
    def __init__(self, n, edges, port):
        edges = tuple(edges)
        if n < 1 or not 0 <= port < n:
            raise ValueError("Bad size or port")
        adj = [[] for _ in range(n)]
        for v,w in edges:
            if v == w or not (0 <= v < n and 0 <= w < n):
                raise ValueError("Invalid internal wire")
            adj[v].append(w)
            adj[w].append(v)
        h = [0]*n
        h[port] = 1
        todo = deque([port])
        while todo:
            u = todo.popleft()
            for v in adj[u]:
                if h[v] == 0:
                    h[v] = h[u]+1
                    todo.append(v)
        if 0 in h:
            raise ValueError("Disconnected graph")
        self.n, self.m, self.port, self.edges, self.h = n,len(edges),port,edges,tuple(h)
        self.columns = tuple((1 << u) | (1 << v) for u,v in edges) + (1 << port,)
        arcs = [(j,u,v) if h[u]>h[v] else (j,v,u) for j,(u,v) in enumerate(edges) if h[u]!=h[v]]
        self.arcs = tuple(arcs)
        self.active = self.arcs + ((self.m,port,None),)
        self.ordered = tuple(sorted(self.active,key=lambda e:(h[e[1]],e[0])))
        self.frozen = tuple(j for j,(u,v) in enumerate(edges) if h[u]==h[v])

    def terminal_parity(self, inputs, start, mask):
        """All possible values of a single parity readout at termination.

        For each initial defect, independently take the XOR along one
        descending path. Sets below have at most two elements.
        """
        if not 0 <= mask < (2 << self.m):
            raise ValueError("Mask width mismatch")
        d = self.bad(inputs,start)
        choices = [set() for _ in range(self.n)]
        for j,u,v in self.ordered:
            bit = (mask>>j)&1
            children = (0,) if v is None else choices[v]
            choices[u].update(bit ^ x for x in children)
        values = {(mask & start).bit_count()%2}
        for v in range(self.n):
            if (d>>v)&1:
                values = {x^y for x in values for y in choices[v]}
        return values

    def bad(self, inputs, state):
        if not 0 <= inputs < (1 << self.n) or not 0 <= state < (2 << self.m):
            raise ValueError("Input/state width mismatch")
        d = inputs
        while state:
            lo = state & -state
            d ^= self.columns[lo.bit_length()-1]
            state ^= lo
        return d

    def potential(self,d):
        return sum(val for i,val in enumerate(self.h) if (d >> i)&1)

    def balance(self, ds, dt, delta):
        # r_v = (initial defect - final defect + in b - out b)/2.
        twice = [((ds>>v)&1)-((dt>>v)&1) for v in range(self.n)]
        for e,u,v in self.active:
            if (delta>>e)&1:
                twice[u] -= 1
                if v is not None:
                    twice[v] += 1
        if any(x%2 for x in twice):
            raise AssertionError("Incompatible boundary or frozen edge")
        return tuple(x//2 for x in twice)

    def flow_graph(self, r):
        # Arcs are (start, end, capacity, cost). Supply is optional,
        # negative balances are demands. The last two nodes are source, sink.
        need = sum(-x for x in r if x < 0)
        arcs = [(u,v,need+1,1) for _,u,v in self.arcs]
        arcs += [(self.n,i,x,0) for i,x in enumerate(r) if x>0]
        arcs += [(i,self.n+1,-x,0) for i,x in enumerate(r) if x<0]
        return need,arcs

    def order(self, ds, counts):
        # A prescribed multiset has a feasible order by Plan.arrange.
        d = ds
        seq = []
        for _ in range(sum(counts)):
            for j,u,_ in self.ordered:
                if counts[j] and (d>>u)&1:
                    d ^= self.columns[j]
                    seq.append(j)
                    counts[j] -= 1
                    break
            else:
                raise AssertionError("Stuck with pending requests")
        return tuple(seq)

    def solve(self, inputs, start, target):
        """All targets are allowed, including nonterminal ones."""
        ds = self.bad(inputs,start)
        dt = self.bad(inputs,target)
        delta = start ^ target
        for j in self.frozen:
            if (delta>>j)&1:
                return Answer(None,None,frozen=j)
        r = self.balance(ds,dt,delta)
        demand,arcs = self.flow_graph(r)
        n = self.n
        flow = [0]*len(arcs)
        while demand:
            distances,parents = residual_paths(n+2,arcs,flow,n)
            if distances[n+1] is None:
                # No arc enters this set in the original drop graph.
                u = tuple(v for v in range(n) if distances[v] is None)
                return Answer(None,None,obstruction=u)
            # One unit at a time: total demand is O(n+m).
            v = n+1
            while v != n:
                vprev,j,sgn = parents[v]
                flow[j] += sgn
                v = vprev
            demand -= 1
        counts = [(delta>>j)&1 for j in range(self.m+1)]
        for k,(j,_,_) in enumerate(self.arcs):
            counts[j] += 2*flow[k]
        dual,_ = residual_paths(n+2,arcs,flow,None)
        return Answer(self.order(ds,counts),self.potential(ds)-self.potential(dt),dual=tuple(dual))

    def verify(self, inputs, start, target, ans):
        """Verify a witness, without trusting optimization or search.

        A valid sequence alone certifies reachability. Reduced costs certify
        minimality. A frozen bit or a predecessor-closed deficit certifies
        impossibility.
        """
        if not __debug__:
            raise RuntimeError("Verification needs assertions. Run without -O.")
        ds,dt = self.bad(inputs,start), self.bad(inputs,target)
        delta = start ^ target
        if ans.frozen is not None:
            assert ans.trace is None and ans.frozen in self.frozen and (delta>>ans.frozen)&1
            return
        assert not any((delta>>j)&1 for j in self.frozen)
        if ans.trace is None:
            u = set(ans.obstruction)
            assert u and u <= set(range(self.n))
            assert not any(v in u and w not in u for _,w,v in self.arcs)
            # Direct cut test uses only initial/final lamps and crossing wires.
            mandatory = sum((delta>>j)&1 for j,a,b in self.active if a in u and b not in u)
            assert sum((ds>>v)&1 for v in u) < mandatory + sum((dt>>v)&1 for v in u)
            return
        z = start
        for j in ans.trace:
            if j == self.m:
                origin = self.port
            else:
                assert 0 <= j < self.m
                v,w = self.edges[j]
                assert self.h[v] != self.h[w]
                origin = max((v,w),key=self.h.__getitem__)
            assert (self.bad(inputs,z)>>origin)&1
            z ^= 1 << j
        assert z == target
        assert len(ans.trace) <= ans.longest == self.potential(ds)-self.potential(dt)
        assert (ans.longest-len(ans.trace)) % 2 == 0
        count = Counter(ans.trace)
        assert count[self.m] <= 1
        r = self.balance(ds,dt,delta)
        _,arcs = self.flow_graph(r)
        flow = [count[j]//2 for j,_,_ in self.arcs]
        net = [0]*self.n
        for (_,u,v),value in zip(self.arcs,flow):
            net[u] += value
            net[v] -= value
        # If a positive-supply vertex absorbed unused pairs, the optimum
        # never needs to discard a unit that was transported there.
        flow.extend(net[i] for i,x in enumerate(r) if x>0)
        flow.extend(-x for x in r if x<0)
        assert len(flow) == len(arcs)
        assert all(net[i]==x or (x>0 and 0<=net[i]<=x) for i,x in enumerate(r))
        d = ans.dual
        assert len(d) == self.n+2
        for (a,b,cap,cost),f in zip(arcs,flow):
            assert 0<=f<=cap
            if f < cap:
                assert cost+d[a]-d[b] >= 0
            if f:
                assert -cost+d[b]-d[a] >= 0


def residual_paths(size,arcs,flow,source):
    # Bellman-Ford. None as source adds a virtual zero arc to every vertex.
    dist = [0 if source is None or i==source else None for i in range(size)]
    parents = [None]*size
    for _ in range(size):
        updated = False
        for j,(a,b,cap,cost) in enumerate(arcs):
            if flow[j] < cap and dist[a] is not None and (dist[b] is None or dist[b]>dist[a]+cost):
                dist[b] = dist[a]+cost
                parents[b] = (a,j,1)
                updated = True
            if flow[j] > 0 and dist[b] is not None and (dist[a] is None or dist[a]>dist[b]-cost):
                dist[a] = dist[b]-cost
                parents[a] = (b,j,-1)
                updated = True
        if not updated:
            return dist,parents
    raise AssertionError("Negative residual cycle")


def reference(M,inputs,start):
    """Layer-by-layer execution on full wire states, independently of flow."""
    # Recompute graph distances without the construction in Machine.
    height = {M.port:1}
    while len(height)<M.n:
        new = {}
        for u,v in M.edges:
            if u in height and v not in height:
                new[v]=min(new.get(v,M.n+1),height[u]+1)
            if v in height and u not in height:
                new[u]=min(new.get(u,M.n+1),height[v]+1)
        assert new
        height.update(new)
    sig = [sum(1<<j for j,e in enumerate(M.edges) if v in e) +
           ((1<<M.m) if v==M.port else 0) for v in range(M.n)]
    current = {start}
    reachable = {}
    steps = 0
    while current:
        assert steps <= M.n*(M.n+1)//2
        nxt = set()
        for s in current:
            reachable.setdefault(s,set()).add(steps)
            for v in range(M.n):
                if ((s & sig[v]).bit_count()+((inputs>>v)&1))%2 == 0:
                    continue
                if v==M.port:
                    nxt.add(s ^ (1<<M.m))
                else:
                    for j,(u,w) in enumerate(M.edges):
                        if (u==v and height[w]<height[v]) or (w==v and height[u]<height[v]):
                            nxt.add(s ^ (1<<j))
        steps += 1
        current=nxt
    return reachable


def compare(M,inputs,start,targets,tally):
    expected = reference(M,inputs,start)
    terminals = [x for x in expected if M.bad(inputs,x)==0]
    for end in targets:
        # Independently regard the mask as choosing a parity observable.
        assert M.terminal_parity(inputs,start,end)=={(x&end).bit_count()%2 for x in terminals}
        ans = M.solve(inputs,start,end)
        M.verify(inputs,start,end,ans)
        lengths = expected.get(end,set())
        actual = set() if ans.trace is None else set(range(len(ans.trace),ans.longest+1,2))
        if lengths!=actual:
            raise AssertionError((M.n,M.edges,M.port,inputs,start,end,ans,lengths))
        if not lengths:
            tally["cut" if ans.frozen is None else "frozen"] += 1
        else:
            tally["reachable"] += 1
            if len(ans.trace)>(start^end).bit_count():
                tally["extra_pairs"] += 1


def regression():
    # Three two-hop routes S→L_i→D. All three together are statically
    # consistent but the single initial defect cannot traverse all three.
    t = Machine(5,[(0,1),(1,4),(0,2),(2,4),(0,3),(3,4)],4)
    assert t.bad(1,127)==0
    no = t.solve(1,0,127)
    t.verify(1,0,127,no)
    assert no.trace is None and no.frozen is None
    feasible = [i for i in range(128) if not t.bad(1,i) and t.solve(1,0,i).trace is not None]
    assert feasible==[67,76,112]
    print("theta: 4 static, 3 reachable; blocked 127; cut", no.obstruction)
    # P-W-S, followed by S-L-D and S-R-D. WS must be used twice.
    t = Machine(6,[(0,1),(1,2),(2,3),(3,5),(2,4),(4,5)],5)
    ans = t.solve(3,0,61)
    t.verify(3,0,61,ans)
    assert len(ans.trace)==7 and ans.longest==9 and ans.trace.count(1)==2
    assert reference(t,3,0)[61] == {7,9}
    print("bridge: Hamming 5, possible {7,9}, shortest trace (edge IDs)",ans.trace)
    # A residual reverse edge is needed to undo the first path chosen.
    m=Machine(7,[(2,4),(2,5),(3,4),(4,6),(5,6),(0,2),(1,3)],6)
    ans=m.solve(15,0,120)
    m.verify(15,0,120,ans)
    assert reference(m,15,0)[120]=={8,10} and len(ans.trace)==8 and 0 not in ans.trace
    from dataclasses import replace
    for fake in [replace(ans,dual=(0,)*(m.n+2)), replace(ans,longest=12),
                 replace(ans,trace=ans.trace[:-1])]:
        try:
            m.verify(15,0,120,fake)
        except AssertionError:
            pass
        else:
            raise AssertionError("Accepted a false optimality witness")
    print("re-routing test: possible {8,10}, rejected 3 bad certificates")
    # Parallel edges, including accessible and frozen alternatives.
    counter = Counter()
    for m in [Machine(2,[(0,1)]*3,1),Machine(3,[(0,1),(0,1),(1,2),(0,2)],2)]:
        for x in range(1<<m.n):
            compare(m,x,0,range(2<<m.m),counter)
    print("parallel",dict(counter))
    # 64 independent diamonds, one shared port. A nonlinear predicate on the
    # terminal route bits can therefore see an entire 64-bit input cube.
    k=64
    edges=[]
    target=0
    inputs=0
    for i in range(k):
        s=3*i
        inputs |= (1<<s)
        edges += [(s,s+1),(s+1,3*k),(s,s+2),(s+2,3*k)]
        target |= 3<<(4*i+2*(i%2))
    m=Machine(3*k+1,edges,3*k)
    ans=m.solve(inputs,0,target)
    m.verify(inputs,0,target,ans)
    assert len(ans.trace)==2*k and ans.longest==3*k
    print("64 diamonds: shortest",len(ans.trace),"longest",ans.longest)


def tests(quick=False):
    regression()
    exact = Counter()
    for n in range(1,4 if quick else 5):
        pairs = list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            edges = [edge for i,edge in enumerate(pairs) if (mask>>i)&1]
            for port in range(n):
                try:
                    machine=Machine(n,edges,port)
                except ValueError as e:
                    if str(e)=="Disconnected graph":
                        continue
                    raise
                for x in range(1<<n):
                    # Translation to start 0 preserves all moves. All initial
                    # defect masks x and target differences are represented.
                    compare(machine,x,0,range(2<<len(edges)),exact)
    print("exhaustive: reset to start zero, all initial lamp and target masks",dict(exact))
    if not quick:
        assert exact['cut']+exact['frozen']+exact['reachable']==80868
    rng=Random(1237901)
    huge=Counter()
    for _ in range(18 if quick else 200):
        n=rng.randrange(5,10)
        edges=[(i,rng.randrange(i)) for i in range(1,n)]
        edges+=rng.sample(list(combinations(range(n),2)),rng.randrange(0,5))
        m=Machine(n,edges,rng.randrange(n))
        inputs=rng.randrange(1<<n)
        start=rng.randrange(2<<m.m)
        # Force some reachable and some arbitrary targets.
        goals=set(reference(m,inputs,start))
        goals.update(rng.randrange(2<<m.m) for _ in range(40))
        compare(m,inputs,start,sorted(goals),huge)
    print("larger seeded multigraphs",dict(huge))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    tests("--quick" in sys.argv)
