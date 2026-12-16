"""交叉检验《完整目标与部分目标》附页。Python 3.11+，只用标准库。

运行  python -B -X utf8 留白与回路.py
点编号 0..n-1，0 是出口点。每根线的编号是输入顺序，最后附加一根出口线。
lights 是初亮向量。p 和 y 分别是指定线掩码和其中目标相对初值的翻转掩码。
check 比较逐步运行、完整目标的整数流、森林补全、独立奇偶位的动态规划。
另逐例核对静态可行解的精确数量。测试不能代替证明。
"""
from collections import Counter, deque
from itertools import combinations
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    part = mask
    while True:
        yield part
        if part == 0:
            break
        part = (part - 1) & mask


def distances(n, edges):
    dist = [None] * n
    dist[0] = 0
    adj = [[] for _ in dist]
    for u, v in edges:
        if u == v or not (0 <= u < n and 0 <= v < n):
            raise ValueError("需要无自环、有效编号的图")
        adj[u].append(v)
        adj[v].append(u)
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] is None:
                dist[v] = dist[u]+1
                q.append(v)
    return dist


def actual(n, edges, dist, lights):
    """只按合法动作遍历。状态含所有线翻转的奇偶，未调用路径分解或网络流。"""
    stack = [(lights, 0)]
    seen, answers = set(), set()
    while stack:
        a, flips = stack.pop()
        if (a, flips) in seen:
            continue
        seen.add((a, flips))
        if a == 0:
            answers.add(flips)
        if a & 1:
            stack.append((a ^ 1, flips ^ (1 << len(edges))))
        for j, (u, v) in enumerate(edges):
            if ((dist[u] > dist[v] and a >> u & 1)
                    or (dist[v] > dist[u] and a >> v & 1)):
                stack.append((a ^ (1 << u) ^ (1 << v), flips ^ (1 << j)))
    return answers


def max_flow_feasible(n, arcs, supply):
    """超源与超汇。整数增广。总供给不大于输入中点数和边数之和。"""
    s, t = n, n+1
    cap = [[0]*(n+2) for _ in range(n+2)]
    if sum(supply) != 0:
        return False
    need = sum(v for v in supply if v > 0)
    for u, v in arcs:
        cap[u][v] += need
    for i, a in enumerate(supply):
        if a > 0:
            cap[s][i] = a
        elif a < 0:
            cap[i][t] = -a
    while need:
        prev = [-1]*(n+2)
        prev[s] = s
        q = deque([s])
        while q and prev[t] == -1:
            u = q.popleft()
            for v, c in enumerate(cap[u]):
                if c > 0 and prev[v] == -1:
                    prev[v] = u
                    q.append(v)
        if prev[t] == -1:
            return False
        v = t
        inc = need
        while v != s:
            u = prev[v]
            inc = min(inc, cap[u][v])
            v = u
        v = t
        while v != s:
            u = prev[v]
            cap[u][v] -= inc
            cap[v][u] += inc
            v = u
        need -= inc
    return True


class Circuit:
    def __init__(self, n, edges):
        self.n, self.edges = n, tuple(edges)
        self.dist = distances(n, edges)
        if None in self.dist:
            raise ValueError("需要连通图")
        self.order = sorted(range(n), key=self.dist.__getitem__, reverse=True)
        self.out = 1 << len(edges)
        self.arcs = {}
        self.down = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            if self.dist[u] == self.dist[v]:
                continue
            if self.dist[u] < self.dist[v]:
                u, v = v, u
            self.arcs[1 << i] = (u, v)
            self.down[u].append((1 << i, v))
        self.movable = sum(self.arcs)
        self.d = len(self.arcs) - n + 1
        self.bases = {}

    def full(self, lights, target):
        """把图外端也包含在流网络中。目标是完整翻转掩码。"""
        if target & ~(self.movable | self.out):
            return False
        supply = [(lights >> v) & 1 for v in range(self.n)] + [-lights.bit_count()]
        arcs = dict(self.arcs)
        arcs[self.out] = (0, self.n)
        for bit in bits(target):
            u, v = arcs[bit]
            supply[u] -= 1
            supply[v] += 1
        if any(a % 2 for a in supply):
            return False
        return max_flow_feasible(self.n+1, arcs.values(), [a//2 for a in supply])

    def basis(self, p):
        """先取留白森林，再用已指定边补成树，保留两类非树边。"""
        if p in self.bases:
            return self.bases[p]
        free = self.movable & ~p
        parent = list(range(self.n))
        def root(v):
            while v != parent[v]:
                v = parent[v]
            return v
        tree = 0
        adj = [[] for _ in parent]
        for pool in (free, self.movable & p):
            for bit in bits(pool):
                u, v = self.arcs[bit]
                a, b = root(u), root(v)
                if a == b:
                    continue
                parent[a] = b
                tree |= bit
                if bit & free:
                    adj[u].append((v, bit))
                    adj[v].append((u, bit))
        # 每个森林分量从叶到根的处理顺序
        order = []
        seen = set()
        for a in range(self.n):
            if a in seen:
                continue
            seen.add(a)
            stack = [a]
            while stack:
                u = stack.pop()
                for v, bit in adj[u]:
                    if v not in seen:
                        order.append((v, u, bit))
                        seen.add(v)
                        stack.append(v)
        result = free & ~tree, self.movable & p & ~tree, order[::-1]
        self.bases[p] = result
        return result

    def cuts(self, p):
        """为每根省略的已指定树边取基本割。另一个写法对应 Projected.Covers。"""
        blank, independent, _ = self.basis(p)
        tree = self.movable & ~(blank | independent)
        certs = {}
        for e in bits(tree & p):
            near = 1  # 出口点所在的一侧
            while True:
                prev = near
                for bit in bits(tree ^ e):
                    u, v = self.arcs[bit]
                    pair = (1 << u) | (1 << v)
                    if near & pair:
                        near |= pair
                if prev == near:
                    break
            side = ((1 << self.n)-1) ^ near
            crossing = sum(bit for bit, (u, v) in self.arcs.items()
                           if (side >> u ^ side >> v) & 1)
            if side & 1 or not crossing & e or crossing & ~(e | independent):
                raise RuntimeError(("cover", self.edges, p, e, side, crossing))
            certs[e] = crossing
        if sum(certs) | independent != p & self.movable:
            raise RuntimeError(("missing pin", self.edges, p))
        return certs

    def fill(self, lights, y, order):
        """已指定线和留白非树边均已填。返回唯一可能的森林补全，无解返回 None。"""
        need = lights ^ (lights.bit_count() % 2)
        for bit in bits(y):
            u, v = self.arcs[bit]
            need ^= (1 << u) ^ (1 << v)
        for u, v, bit in order:
            if need >> u & 1:
                y |= bit
                need ^= (1 << u) ^ (1 << v)
        if need:
            return None
        return y | ((lights.bit_count() % 2)*self.out)

    def projected(self, lights, independent):
        """逐盏灯传播现有集合，不先建两组集合再做笛卡尔积。"""
        possible = {0}
        for v in self.order:
            if not (lights >> v & 1):
                continue
            tables = [set() for _ in range(self.n)]
            tables[v] = possible.copy()
            for u in self.order:
                if tables[u]:
                    for bit, w in self.down[u]:
                        tables[w].update(mask ^ (bit & independent) for mask in tables[u])
            possible = tables[0]
        return possible

    def solve(self, lights, p, y):
        """附页算法。两个指数取较小者。"""
        if y & ~p or p >= 2*self.out:
            raise ValueError("指定掩码和目标不兼容")
        if y & ~(self.movable | self.out):
            return False
        if p & self.out and bool(y & self.out) != bool(lights.bit_count() % 2):
            return False
        y &= self.movable
        blank, independent, order = self.basis(p)
        if self.fill(lights, y, order) is None:
            return False
        if blank.bit_count() <= independent.bit_count():
            for val in subsets(blank):
                target = self.fill(lights, val | y, order)
                if target is not None and self.full(lights, target):
                    return True
            return False
        return y & independent in self.projected(lights, independent)

def direct_static(g, lights):
    """独立地枚举完整终值，逐点检查熄灯。冻结同层线。"""
    values = set()
    for flips in subsets(g.movable | g.out):
        lamps = lights
        for j, (u, v) in enumerate(g.edges):
            if flips >> j & 1:
                lamps ^= (1 << u) | (1 << v)
        lamps ^= int(bool(flips & g.out))
        if not lamps:
            values.add(flips)
    return values


def check(g, lights, pins, stats):
    answers = actual(g.n, g.edges, g.dist, lights)
    statics = direct_static(g, lights)
    if len(statics) != 1 << g.d or not answers <= statics:
        raise RuntimeError((g.edges, lights, statics, answers))
    feasible = {f for f in statics if g.full(lights, f)}
    if feasible != answers:
        raise RuntimeError(("full", g.edges, lights, feasible, answers))
    stats["starts"] += 1
    stats["full_static"] += len(statics)
    stats["full_reachable"] += len(feasible)
    for p, targets in pins:
        blank, independent, order = g.basis(p)
        r, k = blank.bit_count(), independent.bit_count()
        if r+k != g.d:
            raise RuntimeError(("rank", g.edges, p))
        cuts = g.cuts(p)
        reference = min(answers)
        possible = g.projected(lights, independent)
        if possible != {f & independent for f in answers}:
            raise RuntimeError(("projection", g.edges, lights, independent))
        ok = {f & p for f in answers}
        count = Counter(f & p for f in statics)
        for y in targets:
            first = None
            if not (y & ~(g.movable | g.out)) and (not p & g.out or
                    bool(y & g.out) == bool(lights.bit_count() % 2)):
                first = g.fill(lights, y & g.movable, order)
            if count[y] != (0 if first is None else 1 << r):
                raise RuntimeError(("count", g.edges, lights, p, y))
            precheck = (not (y & ~(g.movable | g.out))
                        and (not p & g.out or not ((y ^ reference) & g.out))
                        and all(((y ^ reference) & mask).bit_count() % 2 == 0
                                for mask in cuts.values()))
            if precheck != (first is not None):
                raise RuntimeError(("cuts", g.edges, lights, p, y))
            via_dp = precheck and (y & independent) in possible
            via_flow = first is not None and any(
                g.fill(lights, (y & g.movable) | val, order) in feasible
                for val in subsets(blank))
            if not (via_dp == via_flow == g.solve(lights, p, y) == (y in ok)):
                raise RuntimeError(("answer", g.edges, lights, p, y, via_dp, via_flow))
            stats["cases"] += 1
            stats["yes"] += int(y in ok)
            stats["static_only"] += int(first is not None and y not in ok)
            stats["both_positive"] += int(min(r, k) > 0)
            stats["max_rank"] = max(stats["max_rank"], g.d)
            stats["max_min_rank"] = max(stats["max_min_rank"], min(r, k))


def all_pins(g):
    for p in subsets(2*g.out-1):
        yield p, subsets(p)


def small():
    stats = Counter()
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for chosen in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if chosen >> j & 1]
            if None in distances(n, edges):
                continue
            g = Circuit(n, edges)
            stats["graphs"] += 1
            for lights in range(1 << n):
                check(g, lights, all_pins(g), stats)
    return stats


def random_pins(g, rng):
    masks = {0, g.out, g.movable, 2*g.out-1}
    masks.update(rng.randrange(2*g.out) for _ in range(12))
    for p in sorted(masks):
        ys = {0, p}
        ys.update(rng.randrange(2*g.out) & p for _ in range(14))
        yield p, sorted(ys)


def mixed():
    rng = Random(171201)
    stats = Counter()
    for n in range(2, 9):
        for trial in range(36):
            edges = [(v, rng.randrange(v)) for v in range(1, n)]
            for _ in range(trial % 7):
                u, v = rng.sample(range(n), 2)
                edges.append((u, v))
            rng.shuffle(edges)
            g = Circuit(n, edges)
            stats["graphs"] += 1
            stats["parallel"] += int(len({tuple(sorted(e)) for e in edges}) < len(edges))
            for lights in sorted({0, (1 << n)-1, *(rng.randrange(1 << n) for _ in range(5))}):
                check(g, lights, random_pins(g, rng), stats)
    return stats


if __name__ == "__main__":
    total = Counter()
    for label, experiment in [("simple_n_le_4", small), ("random_seed_171201", mixed)]:
        row = experiment()
        print(label, dict(sorted(row.items())), flush=True)
        total.update({k: v for k, v in row.items() if not k.startswith("max_")})
    print("TOTAL", dict(sorted(total.items())))
    print("All checks passed.")
