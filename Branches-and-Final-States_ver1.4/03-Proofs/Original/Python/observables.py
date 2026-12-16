"""完整停机轨迹上的 r 个乘积读数。Python 3.10+ 标准库，不依赖其他脚本。

    python -B observables.py

Bits 0, 1 分别编码正号、负号。编号 0..m-1 的内边与第 m 位出口共同
组成任意初态 start。inputs 的第 v 位是节点 v 的固定入口乘积。
每个观测 mask 选择若干线，内线和出口沿用上述编号，高位 m+1+v 可再选
节点 v 的固定入口。不同观测允许重叠、为空或线性相关。若一处有多个
独立固定入口且只读其中部分，额外的固定因子等价于对结果作常量异或。

Network(...).readout(masks).joint(inputs, start) 返回可达联合读数集合，
第 j 个读数在每个结果整数的第 j 位。每条合法终止运行可经碰撞替换延长
到无碰撞且保持每条线的终值。此时每盏初灯独立走一条下降路径。反过来，
按初始高度从低到高走完所选路径不会相撞。因此各点的路径贡献先取并，
各盏灯的贡献再取异或和集，最后异或初始线读数。下文直接使用有限集合，
合并一步至多比较 4**r 对；固定 r 时是多项式算法。只计算支持集，不给
路径取概率，不合并过程中的任意前缀。

另取每点一条基准后缀。每条可达下降边的观测列与两端基准后缀做异或，
得一行偏差。某个线性组合固定，当且仅当它消去所有可达偏差。偏差矩阵
秩为 h 时共有 2**(r-h) 种恒定组合，含空组合。此项无需生成联合支持集，
也不要求它填满仿射包。脚本另用原始线态探索和并查集交叉核对。
"""
from collections import Counter, deque
from functools import cached_property, lru_cache
from itertools import combinations
from random import Random


def positions(bits):
    while bits:
        one = bits & -bits
        yield one.bit_length() - 1
        bits ^= one


def rank(rows):
    """二元域上的行秩。"""
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def differences(words):
    anchor = next(iter(words))
    return {x ^ anchor for x in words}


def dot(x, y):
    return (x & y).bit_count() % 2


def project(masks, complete):
    return sum(dot(m, complete) << i for i, m in enumerate(masks))


class Network:
    def __init__(self, n, edges, port):
        self.n, self.edges, self.port = n, tuple(edges), port
        self.m = len(self.edges)
        if not 0 <= port < n:
            raise ValueError("invalid port")
        adj = [[] for _ in range(n)]
        self.columns = []
        for j, (u, v) in enumerate(self.edges):
            if not (0 <= u < n and 0 <= v < n and u != v):
                raise ValueError("invalid edge")
            adj[u].append((j, v))
            adj[v].append((j, u))
            self.columns.append((1 << u) | (1 << v))
        self.columns.append(1 << port)
        height = [0] * n
        height[port] = 1
        queue, self.order = deque([port]), []
        while queue:
            u = queue.popleft()
            self.order.append(u)
            for _, v in adj[u]:
                if not height[v]:
                    height[v] = height[u] + 1
                    queue.append(v)
        if len(self.order) != n:
            raise ValueError("disconnected")
        self.down = [[(j, v) for j, v in adj[u] if height[v] < height[u]]
                     for u in range(n)]

    def lit(self, inputs, start):
        if not 0 <= inputs < (1 << self.n) or not 0 <= start < (2 << self.m):
            raise ValueError("input or wire value out of bounds")
        d = inputs
        for j in positions(start):
            d ^= self.columns[j]
        return d

    def accessible(self, lit):
        """只计下行可达内边，不把出口或孤点计作圈。"""
        nodes, edges = lit, 0
        for u in reversed(self.order):
            if nodes & (1 << u):
                for j, w in self.down[u]:
                    nodes |= 1 << w
                    edges |= 1 << j
        return edges

    def readout(self, masks):
        return Products(self, tuple(masks))


class Products:
    def __init__(self, graph, masks):
        self.graph, self.masks = graph, masks
        if any(not 0 <= m < (2 << (graph.m + graph.n)) for m in masks):
            raise ValueError("observable selects an absent wire")
        # 在观测向量中，哪几位会被翻第 j 根线所改变。
        self.col = [project(masks, 1 << j) for j in range(graph.m+1)]
        ref = [0] * graph.n
        self.gaps = [0] * graph.m
        for u in graph.order:
            if u == graph.port:
                ref[u] = self.col[graph.m]
                continue
            edge, nxt = graph.down[u][0]
            ref[u] = self.col[edge] ^ ref[nxt]
            for j, v in graph.down[u]:
                self.gaps[j] = ref[u] ^ self.col[j] ^ ref[v]

    @cached_property
    def paths(self):
        """仅当要求完整支持集时才进行可能指数大的集合运算。"""
        paths = [set() for _ in range(self.graph.n)]
        paths[self.graph.port].add(self.col[self.graph.m])
        for u in self.graph.order:
            for j, v in self.graph.down[u]:
                paths[u].update(self.col[j] ^ suffix for suffix in paths[v])
        return paths

    def joint(self, inputs, start):
        """仅返回停机时所有可达的 r 位观测值。"""
        d = self.graph.lit(inputs, start)
        initial = project(self.masks, start | (inputs << (self.graph.m+1)))
        values = {initial}
        for v in positions(d):
            values = {old ^ p for old in values for p in self.paths[v]}
        return values

    def constraints(self, inputs, start):
        """组合 a 固定 ⇔ 对返回的每个 g 都有 dot(a,g)=0。"""
        edges = self.graph.accessible(self.graph.lit(inputs, start))
        return {self.gaps[j] for j in positions(edges) if self.gaps[j]}

    def constant_count(self, inputs, start):
        """含空乘积。线性相关观测仍按不同组合掩码计数。"""
        return 1 << (len(self.masks) - rank(self.constraints(inputs, start)))


def cycle_rank(n, edges, selected):
    """直接并查集数圈，孤立点与平行边均可处理。"""
    parent = list(range(n))
    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v
    cycles = 0
    for j in positions(selected):
        u, v = map(root, edges[j])
        if u == v:
            cycles += 1
        else:
            parent[u] = v
    return cycles


def physical_explorer(n, edges, port, inputs):
    """独立参照。不用上面的下降图或路径分解，直接逐线翻动到所有灯灭。
    小图上递归共享后缀；缓存的键保留所有线值，平行线也逐条区分。
    """
    dist = [n] * n
    dist[port] = 0
    for _ in range(n-1):
        for u, v in edges:
            dist[u] = min(dist[u], dist[v]+1)
            dist[v] = min(dist[v], dist[u]+1)
    assert max(dist) < n
    exitbit = 1 << len(edges)
    hits = [sum(1 << j for j, e in enumerate(edges) if u in e)
            | (exitbit if u == port else 0) for u in range(n)]

    @lru_cache(None)
    def explore(state):
        ends = set()
        for u, incident in enumerate(hits):
            if ((inputs >> u) + (state & incident).bit_count()) % 2 == 0:
                continue
            if u == port:
                ends.update(explore(state ^ exitbit))
                continue
            choices = 0
            for i, (a, b) in enumerate(edges):
                if (u == a and dist[b] < dist[u]) or (u == b and dist[a] < dist[u]):
                    ends.update(explore(state ^ (1 << i)))
                    choices += 1
            assert choices
        return frozenset(ends or {state})
    return explore


def check_forms(obs, inputs, start, actual, stats):
    """逐个组合核验分叉后缀判据，另核对固定组合数与仿射秩。"""
    fixed = inputs << (obs.graph.m+1)
    predicted = obs.joint(inputs, start)
    truth = {project(obs.masks, fixed | outcome) for outcome in actual}
    assert predicted == truth
    gaps = obs.constraints(inputs, start)
    assert rank(gaps) == rank(differences(truth))
    # 直接检查每处可达分叉的所有下降后缀，而非仅比较分叉眼前的两条边。
    todo = list(positions(obs.graph.lit(inputs, start)))
    accessible = set(todo)
    while todo:
        for _, w in obs.graph.down[todo.pop()]:
            if w not in accessible:
                accessible.add(w)
                todo.append(w)
    forks = [obs.paths[v] for v in accessible if len(obs.graph.down[v]) > 1]
    count = 0
    for a in range(1 << len(obs.masks)):
        constant = len({dot(a, v) for v in truth}) == 1
        assert constant == all(not dot(a, g) for g in gaps)
        assert constant == all(len({dot(a, p) for p in paths}) == 1 for paths in forks)
        count += constant
    assert count == obs.constant_count(inputs, start)
    stats["linear_masks"] += 1 << len(obs.masks)


def check_projection(graph, active, diffs, subset, stats):
    expected = cycle_rank(graph.n, graph.edges, active)
    hidden = cycle_rank(graph.n, graph.edges, active & ~subset)
    actual = rank(v & subset for v in diffs)
    assert actual == expected - hidden
    stats["edge_subsets"] += 1
    stats[f"dim_{actual}"] += 1


def exhaustive():
    stats = Counter()
    rng = Random(731024)
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for size in range(n-1, len(pairs)+1):
            for edges in combinations(pairs, size):
                for port in range(n):
                    try:
                        graph = Network(n, edges, port)
                    except ValueError as e:
                        if str(e) != "disconnected":
                            raise
                        continue
                    stats["graphs_with_port"] += 1
                    unit = graph.readout(1 << i for i in range(size+1))
                    masks = tuple(rng.getrandbits(n+size+1) for _ in range(4))
                    selected = graph.readout(masks)
                    for inputs in range(1 << n):
                        explore = physical_explorer(n, edges, port, inputs)
                        for start in range(2 << size):
                            actual = explore(start)
                            assert unit.joint(inputs, start) == actual
                            fixed = inputs << (size+1)
                            assert selected.joint(inputs, start) == {
                                project(masks, fixed | word) for word in actual}
                            stats["raw_states"] += 1
                        # 起始全正，每种 inputs 恰好给出一种初始灯集。固定灯集的
                        # 合法动作用法及其翻动掩码与初态线值无关，仿射秩也相同。
                        actual = explore(0)
                        diffs = differences(actual)
                        active = graph.accessible(inputs)
                        assert rank(diffs) == cycle_rank(n, edges, active)
                        assert all(not (v & ~active) for v in diffs)
                        for subset in range(1 << size):
                            check_projection(graph, active, diffs, subset, stats)
                        # 单线向量的任意组合，正好枚举全部内线与出口乘积。
                        check_forms(unit, inputs, 0, actual, stats)
                        stats["lit_sets"] += 1
                        explore.cache_clear()
    assert stats["graphs_with_port"] == 167 and stats["raw_states"] == 80868
    assert stats["linear_masks"] == 80868 and stats["edge_subsets"] == 40434
    print("all simple connected graphs on 1..4 vertices", dict(stats))


def samples():
    rng = Random(312164)
    stats = Counter()
    for case in range(120):
        n = 5 + case % 4
        edges = [(i, rng.randrange(i)) for i in range(1, n)]
        edges += rng.sample(list(combinations(range(n), 2)), 1 + case % 5)
        graph = Network(n, edges, rng.randrange(n))
        inputs, start = rng.getrandbits(n), rng.getrandbits(graph.m+1)
        masks = [rng.getrandbits(n+graph.m+1) for _ in range(4)]
        if case % 2 == 0:
            masks += [masks[0] ^ masks[1], 0]
        obs = graph.readout(masks)
        explore = physical_explorer(n, edges, graph.port, inputs)
        actual = explore(start)
        check_forms(obs, inputs, start, actual, stats)
        active = graph.accessible(graph.lit(inputs, start))
        diffs = differences(actual)
        assert rank(diffs) == cycle_rank(n, edges, active)
        for _ in range(32):
            check_projection(graph, active, diffs, rng.getrandbits(graph.m), stats)
        stats["cases"] += 1
        stats["with_parallel"] += len({frozenset(e) for e in edges}) < len(edges)
        explore.cache_clear()
    print("seed 312164, 5..8 vertices", dict(stats))


def missing_one():
    """r−1 个亮源全连 r+1 个中继。测后 r 根中继到出口点的单线符号。"""
    for r in range(2, 9):
        sources = range(r-1)
        relays = range(r-1, 2*r)
        port = 2*r
        edges = [(s, w) for s in sources for w in relays]
        edges += [(w, port) for w in relays]
        graph = Network(port+1, edges, port)
        inputs = (1 << (r-1)) - 1
        masks = [1 << j for j in range(graph.m-r, graph.m)]
        obs = graph.readout(masks)
        words = obs.joint(inputs, 0)
        assert words == set(range((1 << r)-1))
        assert obs.constant_count(inputs, 0) == 1
        assert rank(differences(words)) == r
        assert all({dot(a, w) for w in words} == {0, 1} for a in range(1, 1 << r))
        if r <= 4:
            explore = physical_explorer(graph.n, edges, port, inputs)
            actual = explore(0)
            stats = Counter()
            check_forms(obs, inputs, 0, actual, stats)
            active, diffs = graph.accessible(inputs), differences(actual)
            assert rank(diffs) == cycle_rank(graph.n, edges, active)
            check_projection(graph, active, diffs, sum(masks), stats)
            print(f"r={r}: {len(actual)} reachable terminal states, "
                  f"{len(words)} joint readouts, affine dimension={r}, "
                  f"constant nonempty combinations=0")
            if r == 3:
                print("readouts:", " ".join(f"{w:03b}" for w in sorted(words)), "missing 111")
            explore.cache_clear()
    print("r=2..8: path DP gives all but the all-negative observation")


def traps():
    edges = ((0,1), (0,2), (1,3), (2,3))
    graph = Network(4, edges, 3)
    # 只比立即分叉的两根边会漏掉下游差异，也会误报后缀补偿。
    for subset, inputs, expected in [(0b0100, 1, {0,1}), (0b1001, 1, {1}),
                                    (0b0001, 4, {0})]:
        obs = graph.readout([subset])
        assert obs.joint(inputs, 0) == expected
        assert obs.constant_count(inputs, 0) == (2 if len(expected) == 1 else 1)
    # 两条分支分别可变，乘积固定。只看一根线时投影秩 1，该线自身圈秩 0。
    obs = graph.readout([1, 2])
    assert obs.joint(1, 0) == {1, 2} and obs.constant_count(1, 0) == 2
    assert cycle_rank(4, edges, 1) == 0
    print("diamond: downstream difference, cancellation, unreachable fork and fixed product passed")


def wide_rank():
    """64 个独立菱形共用出口，每个观察两根上支线。无须列出 2**64 种读数。"""
    k = 64
    edges = []
    masks = []
    inputs = 0
    for i in range(k):
        s = i*3
        inputs |= 1 << s
        masks += [1 << len(edges), 2 << len(edges)]
        edges += [(s,s+1), (s,s+2), (s+1,3*k), (s+2,3*k)]
    graph = Network(3*k+1, edges, 3*k)
    obs = graph.readout(masks)
    assert obs.constant_count(inputs, 0) == (1 << k)
    assert "paths" not in obs.__dict__
    print("64 diamonds: 128 readouts, rank 64, 2^64 constant combinations including empty")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    traps()
    missing_one()
    wide_rank()
    exhaustive()
    samples()
