"""Run with Python 3.10+ and no external packages. No input or output files.

Bits 0 and 1 denote the signs + and -. This checks the edge representation
directly, independently of the defect-state proof in Endpoint.lean.
"""
from collections import Counter, deque
from cmath import exp
from itertools import combinations, permutations, product
from math import pi, sqrt


def bit(word, index):
    return (word >> index) & 1


def parity(word):
    return word.bit_count() % 2


def boundary(edges, ports):
    return [(1 << v) ^ (1 << w) for v, w in edges] + [1 << v for v in ports]


def defects(inputs, state, incidence):
    for e, ends in enumerate(incidence):
        if bit(state, e):
            inputs ^= ends
    return inputs


def distances(n, edges, port):
    neighbours = [[] for _ in range(n)]
    for v, w in edges:
        neighbours[v].append(w)
        neighbours[w].append(v)
    queue = deque([port])
    height = [0] * n
    height[port] = 1
    while queue:
        v = queue.popleft()
        for w in neighbours[v]:
            if not height[w]:
                queue.append(w)
                height[w] = height[v] + 1
    return height


def routes_to_port(height, edges, port):
    """Return allowed pairs (vertex to fix, wire to flip)."""
    routes = [(port, len(edges))]
    for e, (v, w) in enumerate(edges):
        if height[v] != height[w]:
            routes.append((v if height[v] > height[w] else w, e))
    return routes


def repair(n, edges, port, inputs, state, choose=min):
    """Yield (state, list of bad vertices, weight) through the terminal step.

    The n input bits are the local products, one bit per vertex. Bit e of
    state is wire e. The bit after the last internal wire is the output.
    choose receives the available (vertex, wire) pairs, never a target value.
    """
    if n < 1 or not 0 <= port < n or any(not (0 <= u < n and 0 <= v < n and u != v)
                                             for u,v in edges):
        raise ValueError("expected a loop-free graph on vertices 0 through n-1")
    if not 0 <= state < 1 << (len(edges)+1) or not 0 <= inputs < 1 << n:
        raise ValueError("input or state does not fit")
    height = distances(n, edges, port)
    if not min(height):
        raise ValueError("graph must be connected")
    inc = boundary(edges, [port])
    routes = routes_to_port(height, edges, port)
    while True:
        d = defects(inputs, state, inc)
        lit = [v for v in range(n) if bit(d, v)]
        yield state, lit, sum(height[v] for v in lit)
        if not lit:
            break
        options = [(v, e) for v, e in routes if bit(d, v)]
        selected = choose(tuple(options))
        if selected not in options:
            raise ValueError("choose must return a legal move")
        state ^= 1 << selected[1]


def example():
    edges = [(0,1), (0,2), (1,3), (2,3)]
    # Two negative fixed inputs, at S and D. Only the lamp starts negative.
    print("S,L,R,D; wires SL,SR,LD,RD | lamp")
    for choose in [min, max]:
        trace = list(repair(4, edges, 3, 0b1001, 0b10000, choose))
        print(f"{choose.__name__} schedule")
        for s, lit, w in trace:
            signs = ''.join('+-'[bit(s, e)] for e in range(5))
            print(f"  {signs[:4]} | {signs[4]}    bad={''.join('SLRD'[i] for i in lit) or 'none'}    weight={w}")
        assert trace[-1][0] == (0b00101 if choose is min else 0b01010)


def check_network(n, edges, port):
    """Every input, all initial edges and lamp, every legal successor.

    Induction over strictly increasing potential covers every ordering, so
    we need not enumerate full traces. Heights are shortest distances to
    the outside. The last wire (index m) is the output.
    """
    height = distances(n, edges, port)
    assert min(height) > 0
    m = len(edges)
    incidence = boundary(edges, [port])
    routes = routes_to_port(height, edges, port)
    energy = [sum(h for i, h in enumerate(height) if bit(d, i)) for d in range(1 << n)]
    states = transitions = terminals = longest = 0
    for inputs in range(1 << n):
        d = [defects(inputs, s, incidence) for s in range(1 << (m+1))]
        depth = {}
        for s in sorted(range(len(d)), key=lambda s: energy[d[s]]):
            states += 1
            assert parity(d[s]) ^ bit(s, m) == parity(inputs)
            successors = [s ^ (1 << e) for v, e in routes if bit(d[s], v)]
            assert bool(successors) == bool(d[s])
            if not successors:
                terminals += 1
                assert bit(s, m) == parity(inputs)
                depth[s] = 0
            else:
                for t in successors:
                    transitions += 1
                    assert energy[d[t]] < energy[d[s]]
                depth[s] = 1 + max(depth[t] for t in successors)
                assert depth[s] <= energy[d[s]]
        longest = max(longest, max(depth.values()))
    assert terminals == (1 << n) * (1 << (m-n+1))
    return states, transitions, terminals, longest


def graph_tests():
    # All labelled simple connected graphs on 1..4 vertices, each choice of port.
    graphs = placements = states = moves = terminals = longest = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if bit(mask, i)]
            if 0 in distances(n, edges, 0):
                continue
            graphs += 1
            for port in range(n):
                placements += 1
                s, m, t, d = check_network(n, edges, port)
                states += s
                moves += m
                terminals += t
                longest = max(longest, d)
    print(f"connected graphs={graphs}, port choices across graphs={placements}")
    print(f"one port: states={states}, legal moves={moves}, terminal states={terminals}, max steps={longest}")

    # Diamond: S→L, S→R, L→D, R→D. Two free signs at D.
    edges = [(0, 1), (0, 2), (1, 3), (2, 3)]
    inc = boundary(edges, [3, 3])
    for inputs in range(16):
        counts = Counter(s >> 4 for s in range(64) if not defects(inputs, s, inc))
        assert counts == {u: 2 for u in range(4) if parity(u) == parity(inputs)}
    print("two ports on diamond: 16 inputs, 2 legal output pairs, 2 interiors per pair")

    # Relax ONLY the descent condition. At the port one must still flip the lamp.
    # Check both the action and the resulting defects, not only the bit pattern.
    def relaxed_moves(edges, port, d):
        for i, (u, v) in enumerate(edges):
            for start in [u, v]:
                if start != port and bit(d, start):
                    yield start, i
        if bit(d, port):
            yield port, len(edges)

    assert list(relaxed_moves([(0, 1)], 1, 2)) == [(1, 1)]  # no return from port
    edges = [(0, 1), (1, 2)]
    inc = boundary(edges, [2])
    state = 0
    for vertex in [0, 1]:
        d = defects(1, state, inc)
        assert d == 1 << vertex and (vertex, 0) in relaxed_moves(edges, 2, d)
        state ^= 1 << 0
    assert state == 0
    print("without descent, port still forced: A--B--D permits A--B--A")


def ghz_probabilities(angles, coherent=True):
    """Use overlaps with the two basis components, not the cosine formula."""
    def bra(sign, angle, bit_value):
        if bit_value == 0:
            return exp(0.5j * angle) / sqrt(2)
        return sign * exp(-0.5j * angle) / sqrt(2)

    def branch(outcomes, basis):
        a = 1 / sqrt(2)
        for sign, angle in zip(outcomes, angles):
            a *= bra(sign, angle, basis)
        return a

    result = {}
    for signs in product([1, -1], repeat=3):
        a, b = (branch(signs, basis) for basis in [0, 1])
        result[signs] = abs(a+b)**2 if coherent else abs(a)**2 + abs(b)**2
    return result


def ghz_tests():
    from math import cos
    eps = 1e-12
    settings = list(product(range(8), repeat=3))
    for indices in settings:
        angles = tuple(i*pi/4 for i in indices)
        probs = ghz_probabilities(angles)
        mix = ghz_probabilities(angles, coherent=False)
        shifted = ghz_probabilities((angles[0]+2*pi, *angles[1:]))
        assert abs(sum(probs.values()) - 1) < eps
        for (a, b, c), p in probs.items():
            assert abs(p - (1+a*b*c*cos(sum(angles)))/8) < eps
            assert abs(shifted[a,b,c] - p) < eps and abs(mix[a,b,c]-1/8) < eps
        for i, j in combinations(range(3), 2):
            for a, b in product([1, -1], repeat=2):
                p = sum(p for s, p in probs.items() if s[i] == a and s[j] == b)
                assert abs(p - 1/4) < eps
    print(f"GHZ: {len(settings)} angle triples, every marginal pair uniform, branch flip and mixture checked")

    rounds = [(0,0,0), (0,1,1), (1,0,1), (1,1,0)]
    def target(x):
        return (-1)**(sum(x)//2)
    for x in rounds:
        probs = ghz_probabilities(tuple(t*pi/2 for t in x))
        win = sum(p for (a,b,c),p in probs.items() if a*b*c == target(x))
        assert abs(win-1) < eps
    wins = Counter()
    for table in product([1,-1], repeat=6):
        score = sum(table[x]*table[2+y]*table[4+z] == target((x,y,z)) for x,y,z in rounds)
        wins[score] += 1
    assert wins == {1:32, 3:32}
    print(f"carry game: classical tables by number of wins={dict(sorted(wins.items()))}, ideal GHZ=4/4")


def logic_tests():
    # Every Boolean function of three bits, represented by its truth table.
    for table in range(256):
        outcomes = {t & bit(table, x) for t in range(2) for x in range(8)}
        assert (len(outcomes) == 1) == (table == 0)
    print("constancy reduction: checked all 256 Boolean functions on three bits")


def cycle_readouts(successors, readings, initial=0):
    """Classify an explicitly listed finite machine, including non-halting ones.

    Vertex IDs are 0..n-1. Halted vertices repeat their last reading. Return
    (readings on reachable cycles, readings reachable *from* those cycles).
    A singleton first set determines the eventual answer along every path.
    A singleton second set additionally certifies a common deadline.
    """
    n = len(successors)
    if len(readings) != n or not 0 <= initial < n:
        raise ValueError("one reading per state and a valid initial state required")
    graph = [set(row) or {i} for i, row in enumerate(successors)]
    if any(dst < 0 or dst >= n for row in graph for dst in row):
        raise ValueError("successor outside the state space")

    def nonempty_paths(v):
        seen = set()
        todo = list(graph[v])
        while todo:
            w = todo.pop()
            if w not in seen:
                seen.add(w)
                todo.extend(graph[w] - seen)
        return seen

    reachable = {initial} | nonempty_paths(initial)
    cyc, late = set(), set()
    for v in reachable:
        future = nonempty_paths(v)
        if v in future:
            cyc.add(readings[v])
            late.update(readings[u] for u in future)
    return cyc, late


def cycle_tests():
    # A can wait indefinitely, pass through B once, and then stay at C.
    assert cycle_readouts([[0,1], [2], [2]], [0,1,0]) == ({0}, {0,1})
    assert cycle_readouts([[1], [2], [1]], [0,1,1]) == ({1}, {1})
    assert cycle_readouts([[1], [0]], [0,1]) == ({0,1}, {0,1})
    # Independent reference: enumerate all simple cycles, then compute the
    # set of vertices reachable after at least n steps via repeated images.
    count = 0
    for n in range(1,4):
        nodes = range(n)
        for mask in range(1 << (n*n)):
            edges = [{v for v in nodes if bit(mask, i*n+v)} for i in nodes]
            total = [row or {i} for i,row in enumerate(edges)]
            for start in nodes:
                reach = {start}
                for _ in nodes:
                    reach |= {v for u in reach for v in total[u]}
                cyclic = set()
                for length in range(1,n+1):
                    for loop in permutations(reach, length):
                        if all(loop[(i+1) % length] in total[u] for i,u in enumerate(loop)):
                            cyclic.update(loop)
                late = reach
                for _ in nodes:
                    late = {v for u in late for v in total[u]}
                for signs in product([0,1], repeat=n):
                    expected = ({signs[i] for i in cyclic}, {signs[i] for i in late})
                    assert cycle_readouts(edges, signs, start) == expected
                    count += 1
    print(f"cycle criterion: {count} labelled machines including every start, graph and binary readout up to 3 states")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are active")
    example()
    graph_tests()
    ghz_tests()
    logic_tests()
    cycle_tests()
