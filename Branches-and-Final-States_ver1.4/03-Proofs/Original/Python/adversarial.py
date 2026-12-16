"""独立反例搜索与有限复核。Python 3.10+ 标准库，不导入原 check.py。

python adversarial.py          完整默认检查
python adversarial.py --quick  有向图检查缩至三状态，跳过五点缺陷图

没有随机数或外部文件。浮点误差不参与判定。默认枚举规模是复查口径，
不把有限样本外推为一般证明。终点加自环仅用于无限轨迹语义。
"""
import argparse
from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod


def graphs(n):
    """列举所有带标号无向简单图，含不连通图。用全对最短路独立给标号。"""
    vertices = range(n)
    pairs = tuple(combinations(vertices, 2))
    for size in range(len(pairs) + 1):
        for edges in combinations(pairs, size):
            dist = [[0 if u == v else n for v in vertices] for u in vertices]
            for u, v in edges:
                dist[u][v] = dist[v][u] = 1
            for k in vertices:
                for u in vertices:
                    for v in vertices:
                        dist[u][v] = min(dist[u][v], dist[u][k] + dist[k][v])
            yield edges, dist


def incident(n, edges):
    return [tuple(i for i, ends in enumerate(edges) if u in ends) for u in range(n)]


def negatives(signs):
    return frozenset(i for i, s in enumerate(signs) if s == -1)


def lift(fixed, state, touched):
    """直接按有符号整数连乘。state 的最后一项是出口符号。"""
    return negatives(a * prod(state[i] for i in row)
                     for row, a in zip(touched, fixed))


def allowed(n, edges, port, height, *, descend=True, port_first=True):
    """每项是 (要翻的线号，灯位变化集合)。线号 len(edges) 是出口。"""
    routes = [[] for _ in range(n)]
    routes[port].append((len(edges), frozenset({port})))
    for i, (u, v) in enumerate(edges):
        for a, b in ((u, v), (v, u)):
            if (a != port or not port_first) and (not descend or height[b] < height[a]):
                routes[a].append((i, frozenset({a, b})))
    return routes


def defect_graph(n, routes):
    """直接构图，不用势能来给状态排序。每条边记下被处理的亮灯节点。"""
    return {d: [(u, d ^ toggle) for u in d for _, toggle in routes[u]]
            for d in map(negatives, product((1, -1), repeat=n))}


def reverse_peel(arcs):
    """从所有终点倒剥。未被删掉的状态恰好是能抵达有向环的状态。"""
    reverse = {s: [] for s in arcs}
    pending = {}
    for s, transitions in arcs.items():
        pending[s] = len(transitions)
        for _, t in transitions:
            reverse[t].append(s)
    queue = deque(s for s in arcs if pending[s] == 0)
    order = []
    while queue:
        s = queue.popleft()
        order.append(s)
        for prev in reverse[s]:
            pending[prev] -= 1
            if pending[prev] == 0:
                queue.append(prev)
    return order


def path_choices(n, edges, port, height):
    """直接拼接简单最短路，不依赖合法后继生成器。返回沿途逐线翻转掩码。"""
    wire = {frozenset(pair): 1 << i for i, pair in enumerate(edges)}
    output = 1 << len(edges)
    paths = {port: {output}}
    for v in range(n):
        if v == port:
            continue
        paths[v] = set()
        other = [w for w in range(n) if w not in (v, port)]
        for via in permutations(other, height[v]-2):
            route = (v,) + via + (port,)
            bits = [wire.get(frozenset(pair)) for pair in zip(route, route[1:])]
            if None not in bits:
                paths[v].add(output | sum(bits))
        assert paths[v]
    return paths


def fixed_endpoints(n, edges, port, height, routes, order, totals):
    """把到达的每个完整状态按相对起点的翻线掩码分类。

    对同一个起点，掩码相同当且仅当每条实体线最终相同。若亮灯集合相同，
    未来动作序列的选择及相对翻线掩码便一致。因此只需按初始灯集枚举，
    从掩码恢复真实终局时仍需给出原初线态，不能把不同内线掩码混合。
    """
    choices = path_choices(n, edges, port, height)
    prefixes, lowest = {}, {}
    potential = {d: sum(height[v] for v in d) for d in order}
    for d in order:
        allowed_ends = {0: (d, {0})}
        lowest[d] = set() if d else {0}
        low = min((height[v] for v in d), default=0)
        independent = {0}
        for v in d:
            independent = {prior ^ path for prior in independent for path in choices[v]}
            for edge, toggle in routes[v]:
                action = 1 << edge
                after = d ^ toggle
                if height[v] == low:
                    lowest[d].update(action ^ old for old in lowest[after])
                for old, (end, steps) in prefixes[after].items():
                    delta = action ^ old
                    last, possibilities = allowed_ends.setdefault(delta, (end, set()))
                    assert last == end
                    possibilities.update(k+1 for k in steps)
        terminal = set()
        for delta, (end, steps) in allowed_ends.items():
            top = potential[d] - potential[end]
            assert top == max(steps)
            assert steps == set(range(min(steps), top+1, 2))
            totals["reachable_pairs"] += 1
            if not end:
                totals["terminal_pairs"] += 1
                totals["terminal_length_entries"] += len(steps)
                terminal.add(delta)
        assert terminal == lowest[d] == independent
        assert len(terminal) <= 2**(len(edges)-n+1)
        if len(terminal) < 2**(len(edges)-n+1):
            totals["restricted_starts"] += 1
        prefixes[d] = allowed_ends
    return prefixes


def multiset_test(n, height, routes, order, totals):
    """独立核对指定次数的可调度性。把动作序列忘掉顺序，但保留重复边数。

    一边在完整合法运行图上合并每个可达前缀的动作多重集，另一边枚举
    下降方向上所有总数不超过 sum(height) 的非负整数次数向量。
    更长的计划即便从全亮开始也不可能执行。每种次数固定后，每点末灯
    必为 (初灯+入次数−出次数) 模 2，故平衡条件只需额外检查非负性。
    """
    reachable = {}
    for d in order:
        records = {()}
        for v in d:
            for edge, toggle in routes[v]:
                for tail in reachable[d ^ toggle]:
                    records.add(tuple(sorted((edge,) + tail)))
        reachable[d] = records
        totals["dynamic"] += len(records)

    arcs = [(u, i, next(iter(toggle-{u}), None))
            for u, items in enumerate(routes) for i, toggle in items]
    starts = [(d, sum(1 << u for u in d)) for d in order]
    for size in range(sum(height)+1):
        for plan in combinations_with_replacement(arcs, size):
            totals["cases"] += len(starts)
            demand = [0]*n
            for source, _, target in plan:
                demand[source] += 1
                if target is not None:
                    demand[target] -= 1
            counts = tuple(sorted(i for _, i, _ in plan))
            impossible = max(demand) > 1
            required = sum(1 << u for u in range(n) if demand[u] == 1)
            for d, mask in starts:
                balanced = not impossible and required & mask == required
                assert balanced == (counts in reachable[d])
                if balanced:
                    totals["feasible"] += 1
                    if len(counts) > len(set(counts)):
                        totals["repeated"] += 1
                    if all((int(u in d)-demand[u]) % 2 == 0 for u in range(n)):
                        totals["terminal"] += 1


def analyse_lengths(n, edges, port, height):
    """穷举每个亮灯集合的所有后继，用逆拓扑序计算完整步数集合和调度上界。"""
    routes = allowed(n, edges, port, height)
    arcs = defect_graph(n, routes)
    order = reverse_peel(arcs)
    assert len(order) == len(arcs), ("nontermination", edges, port)
    assert sorted(height)[-1] <= n
    assert all(h <= k for k, h in enumerate(sorted(height), 1))
    lengths, low_min, high_max = {}, {}, {}
    witness = None
    for d in order:
        options = arcs[d]
        phi = sum(height[u] for u in d)
        if not d:
            assert not options
            lengths[d] = {0}
            low_min[d] = high_max[d] = 0
            continue
        assert options
        low, high = min(height[u] for u in d), max(height[u] for u in d)
        lengths[d] = {steps + 1 for _, t in options for steps in lengths[t]}
        low_min[d] = 1 + min(low_min[t] for u, t in options if height[u] == low)
        high_max[d] = 1 + max(high_max[t] for u, t in options if height[u] == high)
        assert low_min[d] == max(lengths[d]) == phi <= n*(n+1)//2
        assert high_max[d] <= n
        assert all((phi-steps) % 2 == 0 for steps in lengths[d])
        for u, t in options:
            drop = phi - sum(height[v] for v in t)
            assert drop > 0
            if len(d) == len(t)+2:
                other, = (d - t) - {u}
                assert drop == 1 + 2*height[other]
            else:
                assert drop == 1
        if witness is None and high_max[d] > min(lengths[d]):
            witness = (edges, port, tuple(sorted(d)), high_max[d], min(lengths[d]))
    return routes, lengths, max(high_max.values()), witness, order


def literal_test(n, edges, port, height, routes, lengths):
    """直接遍历每条线的正负号，独立重算两端乘积，不通过异或编码产生后继。"""
    m = len(edges)
    touched = incident(n, edges + ((port,),))
    count = moves = terminal = 0
    for fixed in product((1, -1), repeat=n):
        solutions = 0
        for state in product((1, -1), repeat=m+1):
            d = lift(fixed, state, touched)
            count += 1
            assert (-1)**len(d) == prod(fixed) * state[-1]
            if not d:
                assert state[-1] == prod(fixed) and lengths[d] == {0}
                solutions += 1
                terminal += 1
            for v in d:
                # 重新依照出线规则列举合法线号，包括强制翻出口的情形。
                choices = [m] if v == port else [
                    i for i in touched[v]
                    if any(height[w] < height[v] for w in edges[i])]
                assert choices and choices == [i for i, _ in routes[v]]
                for i, toggle in routes[v]:
                    changed = state[:i] + (-state[i],) + state[i+1:]
                    after = lift(fixed, changed, touched)
                    assert after == d ^ toggle and v not in after
                    moves += 1
        assert solutions == 2**(m-n+1)
    return count, moves, terminal


def repair_tests(quick):
    simple_graphs = placements = states = changes = terminals = 0
    projected = Counter()
    high_witness = None
    totals = Counter()
    plans = Counter()
    rows = []
    for n in range(1, 5 if quick else 6):
        longest = fastest_bound = connected = 0
        for edges, dist in graphs(n):
            if n in dist[0]:
                continue
            connected += 1
            for port in range(n):
                height = [1 + x for x in dist[port]]
                routes, lengths, high_max, w, order = analyse_lengths(n, edges, port, height)
                fixed_endpoints(n, edges, port, height, routes, order, totals)
                longest = max(longest, max(max(s) for s in lengths.values()))
                fastest_bound = max(fastest_bound, high_max)
                high_witness = high_witness or w
                projected[n] += len(lengths)
                if n <= 4:
                    multiset_test(n, height, routes, order, plans)
                    s, c, t = literal_test(n, edges, port, height, routes, lengths)
                    placements += 1
                    states += s
                    changes += c
                    terminals += t
        if n <= 4:
            simple_graphs += connected
        assert longest == n*(n+1)//2 and fastest_bound == n
        rows.append((n, connected, projected[n], longest, fastest_bound))
    assert (simple_graphs, placements, states, changes, terminals) == (
        44, 167, 80868, 170434, 5122)
    print(f"literal signs: {simple_graphs} graphs, {placements} port placements, "
          f"{states} initial states, {changes} moves, {terminals} terminals")
    print("n, graphs, defect configurations, worst steps, worst highest-first:", rows)
    print("highest-first need not minimize steps (edges, port, lit, high, opt):", high_witness)
    print(f"wire parity differences for {sum(projected.values())} starts by lit set:", dict(totals))
    assert plans["dynamic"] == plans["feasible"]
    assert plans["cases"] == 1709076
    print("prescribed arc counts (1..4 vertices):", dict(plans))
    edges = ((0,1), (0,2), (1,3), (2,3))  # SL, SR, LD, RD
    heights = [3,2,2,1]
    routes, _, _, _, order = analyse_lengths(4, edges, 3, heights)
    data = fixed_endpoints(4, edges, 3, heights, routes, order, Counter())
    ends = {mask: sorted(steps) for mask, (end, steps) in data[frozenset({0,2})].items()
            if not end}
    assert ends == {0b0010: [1,3,5], 0b1101: [3,5]}
    print(f"diamond S,R lit: flip SR in {ends[2]} steps or flip SL,LD,RD in {ends[13]} steps")


def counterexamples():
    """只删下降条件时，强制翻出口规则仍然生效；顺便检验删掉两条条件的情况。"""
    for forced, expected in ((True, 3), (False, 2)):
        minimum = None
        for n in range(1, 4):
            for edges, dist in graphs(n):
                if n in dist[0]:
                    continue
                for port in range(n):
                    r = allowed(n, edges, port, dist[port], descend=False, port_first=forced)
                    arcs = defect_graph(n, r)
                    if len(reverse_peel(arcs)) < len(arcs):
                        minimum = minimum or n
        assert minimum == expected
        print(f"no descent: forced port={forced}, smallest cycling graph={minimum} vertices")
    edges = ((0, 1), (1, 2))
    routes = allowed(3, edges, 2, [3,2,1], descend=False, port_first=True)
    touched = incident(3, edges + ((2,),))
    path = ((1,1,1), (-1,1,1), (1,1,1))
    for src, dst in zip(path, path[1:]):
        v, = lift((-1,1,1), src, touched)
        assert (0, frozenset({0,1})) in routes[v]
        assert dst == (-src[0],) + src[1:]
    print("legal two-step loop: A--B--D with fixed signs (-,+,+), "
          "other wires positive, AB flips twice, port D never lit")


def count_boundaries():
    """不连通分量也单独检查。任意有序出口位置（允许重合），不把初态当历史。"""
    cases = valid = 0
    for n in range(1, 5):
        for edges, dist in graphs(n):
            components = sorted({tuple(v for v, d in enumerate(row) if d < n)
                                 for row in dist})
            touched = incident(n, edges)
            # 将每种内线赋值投射到每个节点的局部乘积，按纤维计数。
            fibers = Counter(tuple(prod(state[i] for i in row) for row in touched)
                             for state in product((1,-1), repeat=len(edges)))
            for r in range(4):
                for ports in product(range(n), repeat=r):
                    for fixed in product((1,-1), repeat=n):
                        for outputs in product((1,-1), repeat=r):
                            local = list(fixed)
                            for p, value in zip(ports, outputs):
                                local[p] *= value
                            ok = all(prod(local[v] for v in block) == 1 for block in components)
                            expected = 2**(len(edges)-n+len(components)) if ok else 0
                            assert fibers[tuple(local)] == expected
                            cases += 1
                            valid += ok
    print(f"static boundaries: {cases} cases, {valid} consistent "
          "(0..3 ordered ports, 1..4 vertices, disconnected included)")


def recurring_vertices(adj):
    """Tarjan 强连通分量。保留非平凡分量和带自环的单点分量。"""
    rank, low = {}, {}
    active, stack = set(), []
    cyclic = 0

    def visit(v):
        nonlocal cyclic
        rank[v] = low[v] = len(rank)
        active.add(v)
        stack.append(v)
        for w in adj[v]:
            if w not in rank:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in active:
                low[v] = min(low[v], rank[w])
        if low[v] == rank[v]:
            members = []
            while True:
                w = stack.pop()
                members.append(w)
                active.remove(w)
                if w == v:
                    break
            if len(members) > 1 or v in adj[v]:
                cyclic |= sum(1 << u for u in members)

    for seed in range(len(adj)):
        if seed not in rank:
            visit(seed)
    return cyclic


def backward(rows, cyclic, bits):
    """对所有坏读数集合同时给出逐轨迹稳定性与最早统一期限。

    用整数表示状态子集。pre[B] 是一步内有可能走进 B 的状态。
    从当前状态还无法宣布永久安全，恰好是能到达坏状态。
    等待 k 步再宣布仍可能失败，恰好是能走 k 步后仍不安全。
    逐层删除已可宣布的点，第 k 轮首次删除表明最早统一期限是 k。
    """
    n = len(rows)
    size = 1 << n
    pre = [sum(bit for bit, row in zip(bits, rows) if row & mask)
           for mask in range(size)]
    past = []
    for mask in range(size):
        while True:
            more = mask | pre[mask]
            if more == mask:
                break
            mask = more
        past.append(mask)
    unstable = [past[cyclic & bad] for bad in range(size)]
    deadlines = []
    for bad in range(size):
        unsafe = past[bad]
        ranks = [None if unsafe & bit else 0 for bit in bits]
        for k in range(1, n+1):
            remaining = pre[unsafe]
            if remaining == unsafe:
                break
            removed = unsafe ^ remaining
            assert removed & remaining == 0
            for i, bit in enumerate(bits):
                if removed & bit:
                    ranks[i] = k
            unsafe = remaining
        deadlines.append(ranks)
    return unstable, deadlines


def finite_walks(adj, start, bits):
    """另一方向的核对。只向前展开至 2n−1 步，不查分量或逆向可达性。

    prefix[v] 是走过相同步数并到 v 的历史中，至少有一条见过的点的并集。
    若下一步落到其中一点，可拼出一条对它重复访问的真实历史。
    同一路径上的各次访问只是存在性证人，不能把历史并集当成单条历史。

    任意可达回路上的点都有不超过 n−1 步的前缀和不超过 n 步的回路。
    任意长度至少 2n 的历史可删除最短重复段（长 1..n）直到长度落入
    [n, 2n−1]。故此窗口足以找全任意晚仍可能出现的读数。
    """
    n = len(bits)
    prefix = [0]*n
    prefix[start] = bits[start]
    frontiers, repeated = [bits[start]], 0
    for _ in range(2*n-1):
        future, landing = [0]*n, 0
        for v, visited in enumerate(prefix):
            if visited:
                for w in adj[v]:
                    repeated |= visited & bits[w]
                    future[w] |= visited | bits[w]
                    landing |= bits[w]
        prefix = future
        frontiers.append(landing)
    late, reach = 0, 0
    for t, states in enumerate(frontiers):
        reach |= states
        if t >= n:
            late |= states
    return repeated, late, reach, frontiers[:n]


def deadline_tests(quick):
    total = pathwise = uniform = 0
    for n in range(1, 4 if quick else 5):
        bits = [1 << i for i in range(n)]
        count = good = bound = largest = 0
        for rows in product(range(1, 1 << n), repeat=n):
            # 原始图空行与仅有自环的行在停机补环后相同，按重数计回原始口径。
            multiplicity = 1 << sum(row == bit for row, bit in zip(rows, bits))
            adj = [tuple(v for v, bit in enumerate(bits) if bit & row) for row in rows]
            cyclic = recurring_vertices(adj)
            unstable, deadlines = backward(rows, cyclic, bits)
            for start, bit in enumerate(bits):
                seen_twice, late, reach, early = finite_walks(adj, start, bits)
                assert seen_twice == (reach & cyclic) != 0 and (seen_twice & late) == seen_twice
                m = reach.bit_count()
                for bad in range(1 << n):
                    # 先判最终恒读 0，取互补标签对称地覆盖最终恒读 1。
                    count += multiplicity
                    determined = not (bad & seen_twice)
                    assert determined == (not (unstable[bad] & bit))
                    if determined:
                        good += multiplicity
                    deadline = deadlines[bad][start]
                    if bad & late:
                        assert deadline is None
                    else:
                        bound += multiplicity
                        expected = 0
                        for t, frontier in enumerate(early):
                            if bad & frontier:
                                expected = t+1
                        assert deadline == expected <= m-1 and determined
                        largest = max(largest, deadline)
        assert count == n * 2**(n*n+n)
        assert 0 < 2*bound <= 2*good <= count and largest == n-1
        if n < 3:
            assert good == bound
        else:
            assert good > bound
        print(f"directed n={n}: {count} cases, eventual same bit={2*good}, "
              f"uniform deadline={2*bound}, max finite deadline={largest}")
        total += count
        pathwise += 2*good
        uniform += 2*bound
    print(f"directed total={total}; uniform={uniform}; "
          f"eventual only={pathwise-uniform}; no common limit={total-pathwise}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true")
    options = parser.parse_args()
    counterexamples()
    repair_tests(options.quick)
    count_boundaries()
    deadline_tests(options.quick)
