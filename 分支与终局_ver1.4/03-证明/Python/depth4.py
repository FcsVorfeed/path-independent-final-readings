"""Cross-check partial *terminal* wire targets by move enumeration and matching.
Vertices use indices 0..n-1, with port 0. Edge IDs are list positions, outlet ID len(edges).
lights is a bitmask. A pin is the desired change (xor from the initial sign), 0 or 1.
Python 3.11+, NetworkX. Run with 'python depth4.py'. No Lean verification is implied.
"""
from collections import deque
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

try:
    import networkx as nx
except ImportError:
    # 本项目在 .tools/pylib 中已有 NetworkX。其他环境可用 Python 包管理器安装。
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / ".tools" / "pylib"))
    import networkx as nx

# Labels are tuples. BLANK can absorb any number of surplus tokens.
BLANK = ('blank',)
def perfect(options, needed):
    """Assign one label per token. For each real label L the count is needed[L]+2k."""
    if any(not choices for choices in options):
        return False
    n = len(options)
    mandatory = [key for key, count in needed.items() for _ in range(count)]
    if len(mandatory) > n:
        return False
    if (n - len(mandatory)) % 2:
        mandatory.append(BLANK)
    count = n + len(mandatory)
    adj = [0] * count
    def join(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    for i in range(n):
        for j in range(i):
            if not options[i].isdisjoint(options[j]):
                join(i, j)
        for k, label in enumerate(mandatory):
            if label in options[i]:
                join(i, n+k)
    return blossom(tuple(adj))

@lru_cache(maxsize=32768)
def blossom(adj):
    if not adj:
        return True
    if 0 in adj:
        return False
    graph = nx.Graph()
    graph.add_nodes_from(range(len(adj)))
    graph.add_edges_from((i,j) for i,a in enumerate(adj) for j in range(i) if a >> j & 1)
    pairs = nx.max_weight_matching(graph, maxcardinality=True)
    return len(pairs) * 2 == len(adj)

def levels(n, edges):
    graph = [[] for _ in range(n)]
    for u,v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        graph[u].append(v)
        graph[v].append(u)
    h = [0] * n
    h[0] = 1
    queue = deque([0])
    while queue:
        v = queue.popleft()
        for w in graph[v]:
            if not h[w]:
                h[w] = h[v] + 1
                queue.append(w)
    assert all(h)
    return h

class Network:
    def __init__(self,n,edges):
        self.n, self.edges = n, tuple(edges)
        h = self.h = levels(n,edges)
        self.by_level = [[v for v in range(n) if h[v] == j] for j in range(5)]
        self.down = [[] for _ in range(n)]
        self.static = []
        for e,(v,w) in enumerate(edges):
            if h[v] == h[w]:
                self.static.append(e)
            else:
                if h[v] < h[w]:
                    v,w = w,v
                self.down[v].append((e,w))

    def solve(self,lights,pins,method='auto'):
        """True iff the pins can all hold when the machine halts, within the indicated class."""
        assert all(0 <= e <= len(self.edges) and x in (0,1) for e,x in pins.items())
        assert 0 <= lights < 1<<self.n
        if any(pins.get(e,0) for e in self.static):
            return False
        if pins.get(len(self.edges),lights.bit_count()%2) != lights.bit_count()%2:
            return False
        if method=='auto':
            method='multi' if max(self.h)<=3 else 'simple'
        def active(v):return (lights >> v) & 1
        def starts(H):
            # There are no arrivals at this level. Filter the first edge of each path.
            allowed=[]
            for v in self.by_level[H]:
                choices=self.down[v]
                force=[e for e,w in choices if pins.get(e)==1]
                if len(force)>active(v):
                    return None
                if active(v):
                    opts={w for e,w in choices if e in force} if force else {
                        w for e,w in choices if e not in pins}
                    if not opts:return None
                    allowed.append(opts)
            return allowed
        if method=='simple':
            if max(self.h)>4 or any(len(self.down[c])!=1 for c in self.by_level[2]):
                raise ValueError('four-level construction requires unique downward edge at level two')
            eligible=starts(4)
            if eligible is None:return False
            eligible += [{b} for b in self.by_level[3] if active(b)]
            demand={}
            labels={b:set() for b in self.by_level[3]}
            for c in self.by_level[2]:
                out=self.down[c][0][0]
                if out in pins:
                    demand['c',c]=pins[out]^active(c)
            for b in self.by_level[3]:
                for e,c in self.down[b]:
                    if e in pins:
                        demand['e',e]=pins[e]
                        labels[b].add(('e',e))
                        if ('c',c) in demand:
                            demand['c',c]^=pins[e]
                    elif ('c',c) in demand:
                        labels[b].add(('c',c))
                    else:
                        labels[b].add(BLANK)
            opts=[set().union(*(labels[b] for b in row)) for row in eligible]
            return perfect(opts,demand)
        if method=='multi':
            if max(self.h)>3:
                raise ValueError('multigraph construction requires at most three levels')
            eligible=starts(3)
            if eligible is None:return False
            eligible += [{c} for c in self.by_level[2] if active(c)]
            spare={c for c in self.by_level[2] if any(e not in pins for e,w in self.down[c])}
            need={('c',c):sum(pins.get(e,0) for e,w in self.down[c]) for c in self.by_level[2]}
            opts=[{('c',c) for c in row} | ({BLANK} if row & spare else set()) for row in eligible]
            return perfect(opts,need)
        raise ValueError(method)

def enumerate_terminal(n, edges, lights):
    """Independent reference. Enumerate legal single-edge moves. No matching or path lemma."""
    h=levels(n,edges)
    moves=[(1,1,1<<len(edges))]
    for j,(u,v) in enumerate(edges):
        if h[u]==h[v]:continue
        src=u if h[u]>h[v] else v
        moves.append((1<<src,(1<<u)|(1<<v),1<<j))
    stack=[(lights,0)]
    seen={0}
    finals=set()
    while stack:
        current,marks=stack.pop()
        if not current:
            finals.add(marks)
            continue
        for requirement,delta,ed in moves:
            if current & requirement and marks^ed not in seen:
                seen.add(marks^ed)
                stack.append((current^delta,marks^ed))
    assert finals
    return finals

def layers(widths,limit):
    """Layer-ordered graphs with every vertex attached to the previous layer."""
    lo=0
    prev=[0]
    rows=[]
    for width in widths:
        level=list(range(lo+1,lo+1+width))
        for v in level:
            rows.append([[(v,w) for w,c in zip(prev,counts) for _ in range(c)]
                         for counts in product(range(limit+1),repeat=len(prev)) if any(counts)])
        prev=level
        lo+=width
    for row in product(*rows):
        yield Network(lo+1,tuple(e for part in row for e in part))

def compare(net,lights,finals,pins,method):
    mask=sum(1<<e for e in pins)
    desired=sum(x<<e for e,x in pins.items())
    expected=any(s&mask==desired for s in finals)
    got=net.solve(lights,pins,method)
    assert got==expected,(net.edges,net.h,lights,pins,method,expected,got)
    return got

def all_small(method):
    simple=(method=='simple')
    lim,top,maxn=(1,4,5) if simple else (2,3,4)
    graphs=cases=feasible=0
    for depth in range(1,top+1):
        for widths in product(range(1,maxn),repeat=depth-1):
            if sum(widths)>=maxn:continue
            for net in layers(widths,lim):
                graphs+=1
                m=len(net.edges)
                for lamps in range(1<<net.n):
                    finals=enumerate_terminal(net.n,net.edges,lamps)
                    for p in product((-1,0,1),repeat=m):
                        pins={i:v for i,v in enumerate(p) if v>=0}
                        feasible+=compare(net,lamps,finals,pins,method)
                        cases+=1
    print(method,'base graphs',graphs,'pin cases',cases,'yes',feasible,flush=True)

def random_cases(seed=20261217):
    rng=Random(seed)
    for method in ['simple','multi']:
        nsets,yes=0,0
        for j in range(360):
            depth=4 if method=='simple' else 3
            widths=[rng.randint(1,3) for _ in range(depth-1)]
            layers1=[[0]]
            edges=[]
            for width in widths:
                start=layers1[-1][-1]+1
                row=list(range(start,start+width))
                for u in row:
                    for v in rng.sample(layers1[-1],rng.randint(1,len(layers1[-1]))):
                        edges.extend([(u,v)]*(1 if method=='simple' else rng.randint(1,3)))
                for u,v in combinations(row,2):
                    if rng.random()<.35:edges.append((u,v))
                layers1.append(row)
            n=layers1[-1][-1]+1
            rng.shuffle(edges)
            edges=[(u,v) if rng.getrandbits(1) else (v,u) for u,v in edges]
            net=Network(n,edges)
            if method=='multi' and len(edges)>18:continue
            lamps=rng.randrange(1<<n)
            finals=enumerate_terminal(n,edges,lamps)
            for i in range(25):
                target=rng.choice(sorted(finals)) if i%3==0 else rng.randrange(1<<(len(edges)+1))
                pins={a:(target>>a)&1 for a in range(len(edges)+1) if rng.random()<.5}
                yes+=compare(net,lamps,finals,pins,method)
                nsets+=1
        print(method,'random pin cases',nsets,'yes',yes,flush=True)

def gadget(q,triples,parallel):
    # D = 0. X and Y are 1..q and q+1..2q. Z is 2q+1..3q.
    E=[]; pins={}
    for z in range(q):
        for side in range(2):
            u=2*q+1+z
            pins[len(E)]=1
            if parallel:
                E.append((u,0))
            else:
                r=3*q+1+2*z+side
                E.extend(((u,r),(r,0)))
    first=(3 if parallel else 5)*q + 1
    for i,(x,y,z) in enumerate(triples):
        v=first+i
        E.extend(((1+x,v),(1+q+y,v)))
        pins[len(E)]=0
        E.append((v,1+2*q+z))
    return first+len(triples),E,(1<<(2*q+1))-2,pins

def all_triples():
    q=2
    items=list(product(range(q),repeat=3))
    count=yes=0
    for bits in range(1<<len(items)):
        trips=[v for i,v in enumerate(items) if bits>>i&1]
        if not all(len({v[j] for v in trips})==q for j in (0,1)):
            continue
        perfect3=any(all(len({v[j] for v in subset})==q for j in range(3))
                     for subset in combinations(trips,q))
        count+=1
        yes+=perfect3
        for parallel in (True,False):
            n,edges,lamps,pins=gadget(q,trips,parallel)
            h=levels(n,edges)
            assert max(h)==(4 if parallel else 5)
            assert (len(set(edges))<len(edges))==parallel
            mask=sum(1<<e for e in pins)
            want=sum(x<<e for e,x in pins.items())
            finals=enumerate_terminal(n,edges,lamps)
            assert any(v&mask==want for v in finals)==perfect3,(trips,parallel)
    print('3DM, q=2, X and Y covered:',count,'of which perfect:',yes,'both gadgets verified',flush=True)

if __name__=='__main__':
    print('Python',sys.version.split()[0],'NetworkX',nx.__version__,flush=True)
    all_small('simple')
    all_small('multi')
    random_cases()
    all_triples()
