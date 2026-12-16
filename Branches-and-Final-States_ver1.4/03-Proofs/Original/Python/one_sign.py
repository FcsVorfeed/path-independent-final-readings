"""三维匹配归约的两种单符号版本。只需 Python 3.10+ 标准库。

运行 python one_sign.py。实例中 q>=1，三个坐标域均是 0..q-1，输入三元组
不重复，每个元素至少出现一次。孤立元素可直接判 NO 或映到固定的无解实例。
全部内线和单出口初始为正。固定入口为负的点列在 graph.lit 中。

图的层次和方向为 {X,Y,可选的 U}→T→Z→R→D→外，均严格降一层。
负号版：每个三元组有一个初亮的专属叶子 U。含 z 的三元组有 r_z 个，
则 z 有 r_z+2 个专属中转点 R。只要求 T→Z 和 Z→R 的终值全部为负。
正号版：每个 z 有两个专属 R，均初亮；没有 U。只要求 T→Z 和 R→D
的终值全部为正。正号版问的是停机时的符号，若只问是否曾出现，初态就满足。
两版中 X 和 Y 处的点都初亮，T、Z、D 均初暗，未指定的内线和出口自由。

独立对照有三步。
1. 直接在输入三元组中枚举两组排列，作为三维匹配真值。
2. 从实际网络生成每盏初灯的所有最短下降路径，按指定线上的奇偶投影分组，
   折半枚举每组的异或支持集。每个 YES 证人都回到原线态上逐步检查合法性。
   每个实例还回放一个不满足指定符号的完整运行，用于核验读数不恒定。
3. 对小样本穷举全线态转移，与步骤 2 的全部投影结果比较，含有解和无解例。

步骤 2 的理由：若两个亮点 v→w 相撞，可先从 w 走一步，接着 v→w，
再从 w 沿同一条线走一步，完整终态不变。反复延长两步，至多到初始势能，
最后每盏初灯都独立沿最短路到出口。反向将每盏灯选定的路径按初始高度
从低到高依次走完，前一条已清空，下一条的下游必暗。这种折半法仅用于
小例核验，运行时间可能指数增长。测试数量按带标号输入三元组集合计。
"""
from collections import Counter, deque
from itertools import combinations, permutations, product
from math import prod


NO_TRIPLES = ((0, 0, 0), (0, 1, 1), (1, 0, 1))


def covered(q, triples):
    return q > 0 and all({t[j] for t in triples} == set(range(q)) for j in range(3))


def matching(q, triples):
    pool = set(triples)
    xs = range(q)
    for ys in permutations(xs):
        for zs in permutations(xs):
            if all((x, ys[x], zs[x]) in pool for x in xs):
                return True
    return False


class Graph:
    def __init__(self, q, triples, negative):
        if not covered(q, triples) or len(set(triples)) != len(triples):
            raise ValueError("expected a covered set of distinct triples")
        self.edges = []
        self.lit = {(side, i) for side in ("X", "Y") for i in range(q)}
        self.pins = 0
        self.negative = negative
        hub = ("D",)

        def add(u, v, pin=False):
            if pin:
                self.pins |= 1 << len(self.edges)
            self.edges.append((u, v))

        frequency = Counter(z for x, y, z in triples)
        for i, (x, y, z) in enumerate(triples):
            t = ("T", i)
            add(("X", x), t)
            add(("Y", y), t)
            if negative:
                self.lit.add(("U", i))
                add(("U", i), t)
            add(t, ("Z", z), True)
        for z in range(q):
            for j in range(frequency[z]+2 if negative else 2):
                r = ("R", z, j)
                if not negative:
                    self.lit.add(r)
                add(("Z", z), r, negative)
                add(r, hub, not negative)
        add(hub, None)
        self.goal = self.pins if negative else 0

        # 不直接相信声明的层，按无向图独立计算每个点到出口外的距离。
        vertices = {v for pair in self.edges for v in pair}
        self.edge_ids = {v: [i for i, ends in enumerate(self.edges) if v in ends]
                         for v in vertices}
        self.height = {None: 0}
        queue = deque([None])
        while queue:
            v = queue.popleft()
            for i in self.edge_ids[v]:
                a, b = self.edges[i]
                w = b if v == a else a
                if w not in self.height:
                    self.height[w] = self.height[v]+1
                    queue.append(w)
        assert vertices == set(self.height) and max(self.height.values()) == 5
        assert len(set(self.edges)) == len(self.edges)
        assert all(self.height[u] == self.height[v]+1 for u, v in self.edges)
        self.inside = tuple(sorted(vertices - {None}))
        self.out = {v: [i for i in self.edge_ids[v] if self.edges[i][0] == v]
                    for v in self.inside}
        assert all(self.out.values()) and self.pins and self.lit

    def routes(self, v):
        """只看实体边，生成从 v 走到出口外的每种下降路径。"""
        if v is None:
            yield ()
            return
        for i in self.out[v]:
            for tail in self.routes(self.edges[i][1]):
                yield (i,) + tail

    def replay(self, paths):
        """不按投影判定动作合法性。逐步重乘相邻线号的真实正负值。"""
        assert set(paths) == self.lit
        signs = [1]*len(self.edges)
        def bright(v):
            external = -1 if v in self.lit else 1
            return external * prod(signs[j] for j in self.edge_ids[v]) == -1
        for source in sorted(paths, key=lambda v: (self.height[v], v)):
            current = source
            for i in paths[source]:
                u, v = self.edges[i]
                assert u == current and bright(u) and self.height[v] < self.height[u]
                signs[i] *= -1
                current = v
            assert current is None
        assert all(not bright(v) for v in self.inside)
        assert signs[-1] == (-1)**len(self.lit)
        return sum(1 << i for i, s in enumerate(signs) if s == -1) & self.pins

    def forward_projections(self):
        """小图附加核对。逐步遍历所有可达全线态，不要求先走哪个亮点。"""
        incident = {v: sum(1 << j for j in self.edge_ids[v]) for v in self.inside}
        reached = {0}
        todo = [0]
        terminals = set()
        while todo:
            state = todo.pop()
            stopped = True
            for v in self.inside:
                if ((incident[v] & state).bit_count() + int(v in self.lit)) % 2 == 0:
                    continue
                stopped = False
                for j in self.out[v]:
                    nxt = state ^ (1 << j)
                    if nxt not in reached:
                        reached.add(nxt)
                        todo.append(nxt)
            if stopped:
                terminals.add(state & self.pins)
        return terminals, len(reached)


def combine(group):
    """相同投影只留一份最短路选择。键是指定线的翻动奇偶掩码。"""
    choices = {0: ()}
    for source, routes in group:
        updated = {}
        for prev, history in choices.items():
            for bitset, path in routes.items():
                delta = prev ^ bitset
                if delta not in updated:
                    updated[delta] = history + ((source, path),)
        choices = updated
    return choices


def verify(graph, expected, traverse, totals):
    default = {}
    all_routes = []
    for v in sorted(graph.lit):
        options = {}
        for route in graph.routes(v):
            projection = sum(1 << i for i in route) & graph.pins
            options.setdefault(projection, route)
        all_routes.append((v, options))
        default[v] = next(iter(options.values()))
    # 每个 Z 都只用第一个 R：其余 R 可保证至少一个指定符号不符。
    assert graph.replay(default) != graph.goal
    totals["violating_replay"] += 1

    # 按未压缩时的分支乘积分成两组，无须枚举完整线态图。
    halves, cost = [[], []], [1, 1]
    for v, options in sorted(all_routes, key=lambda pair: -len(pair[1])):
        i = int(cost[0] > cost[1])
        halves[i].append((v, options))
        cost[i] *= len(options)
    left, right = map(combine, halves)
    found = next((key for key in left if key ^ graph.goal in right), None)
    assert (found is not None) == expected, (graph.negative, graph.edges, expected)
    if found is not None:
        witness = dict(left[found] + right[found ^ graph.goal])
        assert graph.replay(witness) == graph.goal
        totals["satisfying_replay"] += 1
    if traverse:
        actual, size = graph.forward_projections()
        assert actual == {a ^ b for a in left for b in right}
        totals["full_searches"] += 1
        totals["full_states"] += size


def tests():
    counts = Counter()
    stats = {True: Counter(), False: Counter()}
    for q, limit in ((1, 1), (2, 8), (3, 4)):
        pool = tuple(product(range(q), repeat=3))
        for size in range(q, limit+1):
            for triples in combinations(pool, size):
                if not covered(q, triples):
                    continue
                yes = matching(q, triples)
                counts[q, yes] += 1
                traverse = (q <= 2 and size == q) or (q == 2 and triples == NO_TRIPLES)
                for negative in (True, False):
                    verify(Graph(q, triples, negative), yes, traverse, stats[negative])
        print(f"q={q}, |T|<={limit}, covered: YES={counts[q,True]}, NO={counts[q,False]}")
    assert counts == {(1,True):1, (2,True):175, (2,False):18, (3,True):900, (3,False):1026}
    for negative, totals in stats.items():
        assert totals["violating_replay"] == sum(counts.values())
        assert totals["satisfying_replay"] == sum(c for (_, ok), c in counts.items() if ok)
        print("negative pins" if negative else "positive pins", dict(totals))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled. Run without -O.")
    tests()
