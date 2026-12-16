"""单条可能路径至多经过几根指定内线？独立程序复查。
Python 3.11+，NetworkX。运行 python -B -X utf8 path_pins.py。
输入点编号 0..n-1，0 是出口点。边编号为列表下标，末尾附一根出口线。
show 和 want 是指定线和指定翻转值的位掩码，1 表示与初值相反。
limit 只数真实下降路径上的指定内线，排除同层线和独立出口线。
小图真值由原规则逐步翻线计算。这里没有调用 depth4.py、one_sign.py 或 Lean。
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product, permutations
from pathlib import Path
from random import Random
import sys

try:
    import networkx as nx
except ImportError:
    for path in Path(__file__).resolve().parents:
        lib = path / ".tools" / "pylib"
        if (lib / "networkx").is_dir():
            sys.path.insert(0, str(lib))
            break
    import networkx as nx


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            return
        sub = (sub-1) & mask


@lru_cache(maxsize=65536)
def blossom(adj):
    """一般图最大匹配是否完美。空图按存在完美匹配处理。"""
    if not adj:
        return True
    if len(adj) % 2 or 0 in adj:
        return False
    G = nx.Graph()
    G.add_nodes_from(range(len(adj)))
    G.add_edges_from((i, j) for i, mask in enumerate(adj) for j in range(i) if mask >> j & 1)
    return len(nx.max_weight_matching(G, maxcardinality=True))*2 == len(adj)


def assign(choices, odd, blank):
    """每张 choices 表示该单位可选的标签集合。odd 是必须有奇数次的标签。"""
    m = len(choices)
    if odd.bit_count() > m:
        return False
    forced = list(bits(odd))
    if (m-len(forced)) % 2:
        forced.append(blank)
    adj = [0]*(m+len(forced))
    def pair(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    for i, tags in enumerate(choices):
        for j in range(i):
            if tags & choices[j]:
                pair(i, j)
        for j, label in enumerate(forced, m):
            if tags & label:
                pair(i, j)
    return blossom(tuple(adj))


class Board:
    def __init__(self, n, edges):
        self.n, self.edges = n, tuple(edges)
        self.exit = 1 << len(edges)
        self.all = (self.exit << 1)-1
        adj = [[] for _ in range(n)]
        for u, v in edges:
            if u == v or not 0 <= u < n or not 0 <= v < n:
                raise ValueError("无自环的合法编号图")
            adj[u].append(v)
            adj[v].append(u)
        h = [0]*n
        h[0] = 1
        queue = deque([0])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if not h[v]:
                    queue.append(v)
                    h[v] = h[u]+1
        if 0 in h:
            raise ValueError("不连通")
        self.h = h
        self.byheight = sorted(range(n), key=h.__getitem__)
        self.down = [[] for _ in range(n)]
        self.frozen = 0
        for i, (u,v) in enumerate(edges):
            if h[u] == h[v]:
                self.frozen |= 1 << i
                continue
            if h[u] < h[v]:
                u,v = v,u
            self.down[u].append((1 << i, v))
        # 不将出口线混作标签。该位在算法内部兼作空标签。
        self.live = (self.exit-1) ^ self.frozen
        self.labels = {}
        self.table = {0: frozenset({0})}

    def options(self, lights, show):
        marks = show & self.live
        if marks not in self.labels:
            hits = [0]*self.n
            tags = [0]*self.n
            tags[0] = self.exit
            for u in self.byheight[1:]:
                for e,v in self.down[u]:
                    hits[u] = max(hits[u], hits[v]+int(bool(e & marks)))
                    tags[u] |= e if e & marks else tags[v]
            self.labels[marks] = hits, tags
        hits,tags = self.labels[marks]
        starts = [i for i in range(self.n) if lights >> i & 1]
        return max((hits[i] for i in starts), default=0), tuple(tags[i] for i in starts)

    def decide(self, lights, show, want):
        if not 0 <= lights < 1 << self.n or not 0 <= show <= self.all or want & ~show:
            raise ValueError("输入超界")
        limit, choices = self.options(lights, show)
        if limit > 1:
            raise ValueError("不适用于单路径遇到两根或更多指定内线的情况")
        if want & self.frozen:
            return False
        if show & self.exit and bool(want & self.exit) != bool(lights.bit_count() % 2):
            return False
        return assign(choices, want & self.live, self.exit)

    def finals(self, lights):
        """独立真值。对当前每盏灯和每个合法方向各走一步。只缓存相同初亮向量的后续翻转掩码。"""
        if lights in self.table:
            return self.table[lights]
        out = set()
        if lights & 1:
            out.update(self.exit ^ y for y in self.finals(lights ^ 1))
        for j,(u,v) in enumerate(self.edges):
            if ((self.h[u] > self.h[v] and lights >> u & 1) or
                    (self.h[v] > self.h[u] and lights >> v & 1)):
                after = lights ^ (1 << u) ^ (1 << v)
                out.update((1 << j) ^ y for y in self.finals(after))
        self.table[lights] = frozenset(out)
        return self.table[lights]

    def actual_gadget(self, lights, show, want):
        """逐步搜索指定线终值。只按真实亮灯走，不给初灯预先分路。"""
        # 若某个指定值仍不对，且没有亮灯可能抵达该线的起点，可安全放弃当前分支。
        may = [0]*self.n
        may[0] = self.exit
        for u in self.byheight[1:]:
            for e,v in self.down[u]:
                may[u] |= e | may[v]
        @lru_cache(None)
        def search(state, diff):
            if not state:
                return diff == 0
            lit = [i for i in self.byheight if state >> i & 1]
            change = 0
            for u in lit:
                change |= may[u]
            if diff & ~change:
                return False
            for u in lit:
                if u == 0:
                    if search(state ^ 1, diff ^ (self.exit & show)):
                        return True
                else:
                    for e,v in self.down[u]:
                        if search(state ^ (1 << u) ^ (1 << v), diff ^ (e & show)):
                            return True
            return False
        yes = search(lights, want)
        states = search.cache_info().misses
        search.cache_clear()
        return yes, states

def trial(g, lights, show, targets, stats):
    degree, choices = g.options(lights,show)
    # 独立枚举从每盏初灯出发的完整下降路径，核对最大次数和所有可选标签。
    def route(u,mask):
        if u == 0:
            yield mask
        else:
            for e,v in g.down[u]:
                yield from route(v,mask | (show & e))
    walks = [set(route(v,0)) for v in range(g.n) if lights >> v & 1]
    actual_limit = max((m.bit_count() for group in walks for m in group),default=0)
    assert degree == actual_limit
    if degree > 1:
        return
    assert tuple(sum(m or g.exit for m in group) for group in walks) == choices
    real = {end & show for end in g.finals(lights)}
    for w in targets:
        computed = g.decide(lights, show, w)
        if computed != (w in real):
            raise RuntimeError((g.edges, lights, show, w, choices, real, computed))
        stats["cases"] += 1
        stats["feasible"] += int(computed)
        stats["zero_pin_path" if degree == 0 else "one_pin_path"] += 1
        stats["all_dark"] += int(lights==0)
        stats["outlet_pinned"] += int(bool(show & g.exit))
        stats["frozen_pinned"] += int(bool(show & g.frozen))
        stats["uses_star_option"] += int(any(a & g.exit for a in choices))
        stats["depth_ge_5"] += int(max(g.h) >= 5)


def exhaustive(max_n, copies):
    stats = Counter()
    for n in range(1,max_n+1):
        pairs = list(combinations(range(n),2))
        for counts in product(range(copies+1),repeat=len(pairs)):
            if copies > 1 and 2 not in counts:
                continue
            edges = [pair for pair,c in zip(pairs,counts) for _ in range(c)]
            try:
                g = Board(n,edges)
            except ValueError:
                continue
            stats["graphs"] += 1
            for lights in range(1 << n):
                for show in range(g.all+1):
                    trial(g, lights, show, subsets(show), stats)
    return stats


def random_cases():
    rng = Random(201611)
    stats = Counter()
    for n in range(5,11):
        for j in range(12):
            depth = rng.randrange(3,n+1)
            levels = [[i] for i in range(depth)]
            for i in range(depth,n):
                rng.choice(levels[1:]).append(i)
            edges=[(u,rng.choice(levels[k-1])) for k in range(1,depth) for u in levels[k]]
            for _ in range(j%6):
                k = rng.randrange(1,depth)
                u = rng.choice(levels[k])
                v = rng.choice(levels[k-1]+[x for x in levels[k] if x!=u])
                edges.append((v,u))
            rng.shuffle(edges)
            g = Board(n,edges)
            stats["graphs"] += 1
            for lights in sorted({0,(1 << n)-1,*(rng.randrange(1 << n) for _ in range(10))}):
                tests = {0,g.exit,g.all}
                for _ in range(13):
                    tests.add(rng.randrange(g.all+1))
                    step = rng.randrange(2,depth+1)
                    tests.add((rng.randrange(g.all+1) & (g.frozen | g.exit)) |
                              sum(e for u in levels[step-1] for e,_ in g.down[u] if rng.randrange(2)))
                for mask in sorted(tests):
                    goals={0,mask}
                    goals.update(rng.randrange(g.all+1) & mask for _ in range(8))
                    trial(g,lights,mask,sorted(goals),stats)
    return stats


def teams(q, triples, keep):
    """五层归约。keep=False 是一正两负的原构造，keep=True 对照 one_sign.py 正号版。"""
    # 点顺序 D、X、Y、Z、各 z 的两个中继、队伍。所有内线初始为正。
    edges = []
    pins = want = 0
    lights = sum(1 << i for i in range(1,1+2*q))
    def add(u,v,bit=None):
        nonlocal pins,want
        if bit is not None:
            pins |= 1 << len(edges)
            want |= bit << len(edges)
        edges.append((u,v))
    for zi in range(q):
        z = 1+2*q+zi
        for b in (0,1):
            r = 1+3*q+2*zi+b
            if keep:
                lights |= 1 << r
            add(z, r, None if keep else 1)
            add(r, 0, 0 if keep else None)
    for i,(x,y,z) in enumerate(triples):
        t = 1+5*q+i
        add(1+x,t)
        add(1+q+y,t)
        add(t,1+2*q+z,0)
    g = Board(1+5*q+len(triples), edges)
    assert len(set(frozenset(e) for e in edges)) == len(edges)
    assert max(g.h) == 5 and g.options(lights,pins)[0] == 2
    return g,lights,pins,want


def check_two():
    stats = Counter()
    for q in (1,2):
        pool = list(product(range(q),repeat=3))
        for sub in range(1 << len(pool)):
            triples = [t for i,t in enumerate(pool) if sub >> i & 1]
            if any(len({t[j] for t in triples}) != q for j in (0,1)):
                continue
            truth = any(all((x,ys[x],zs[x]) in triples for x in range(q))
                        for ys in permutations(range(q)) for zs in permutations(range(q)))
            stats[f"q{q}_catalogues"]+=1
            stats[f"q{q}_solutions"]+=int(truth)
            for keep in (False,True):
                g,l,p,w=teams(q,triples,keep)
                found,visited = g.actual_gadget(l,p,w)
                if found != truth:
                    raise RuntimeError(("3DM",q,triples,keep,truth,found))
                stats["gadget_cases"] += 1
                stats["visited_states_total"] += visited
                if q==1 or len(triples)==q:
                    unpruned = any((p & y)==w for y in g.finals(l))
                    assert unpruned == truth
                    stats["full_outcomes_checks"] += 1
    return stats


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("请关闭 Python 优化，以保留检查语句。")
    print("Python",sys.version.split()[0],"NetworkX",nx.__version__,flush=True)
    total=Counter()
    for title,fn in (("simple n<=4",lambda:exhaustive(4,1)),
                     ("non-simple n<=3, at most 2 copies",lambda:exhaustive(3,2)),
                     ("mixed n=5..10 seed=201611",random_cases)):
        group=fn()
        total.update(group)
        print(title,dict(sorted(group.items())),flush=True)
    print("limit <= 1",dict(sorted(total.items())),flush=True)
    print("limit = 2",dict(sorted(check_two().items())),flush=True)
    print("No differences found.")
