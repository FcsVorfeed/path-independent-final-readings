"""Independent finite checks of the network claims. Python 3.10+, standard library.

No code from the paper or third-party graph packages is used. The vertex numbered
0 is the port. Fixed negative inputs and lamp bits are encoded by 1. Every wire
bit records xor from its initial value. Changing the initial wire assignment and
adjusting the fixed inputs to give identical lamps preserves the full dynamics.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product


def indices(a):
    while a:
        x = a & -a
        yield x.bit_length() - 1
        a ^= x


def submasks(m):
    a = m
    while True:
        yield a
        if not a:
            return
        a = (a - 1) & m


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            col = x.bit_length() - 1
            if col not in basis:
                basis[col] = x
                break
            x ^= basis[col]
    return len(basis)


class Graph:
    def __init__(self, n, pairs):
        self.n, self.pairs = n, tuple(pairs)
        # Compute shortest heights by repeated relaxation, using the external
        # port as the single base case. Tied levels have no legal orientation.
        h = [1] + [n + 1] * (n - 1)
        for _ in range(n):
            for i, j in self.pairs:
                h[i] = min(h[i], h[j] + 1)
                h[j] = min(h[j], h[i] + 1)
        self.h = h
        assert max(h) <= n
        m = len(self.pairs)
        self.out = 1 << m
        self.moves = [[] for _ in range(n)]
        self.moves[0].append((self.out, n))
        self.lamp_delta = {self.out: 1}
        self.mask = 0
        for j, (u, v) in enumerate(self.pairs):
            bit = 1 << j
            self.lamp_delta[bit] = 1 << u | 1 << v
            if h[u] == h[v]:
                continue
            if h[u] < h[v]:
                u, v = v, u
            assert h[u] == h[v] + 1
            self.moves[u].append((bit, v))
            self.mask |= bit
        # Descending transitive closure computed in height order.
        self.desc = [set() for _ in range(n + 1)]
        for v in sorted(range(n), key=h.__getitem__):
            self.desc[v] = {v}
            for _, w in self.moves[v]:
                self.desc[v].update(self.desc[w])

    def flip(self, init, f):
        for j in indices(f):
            init ^= self.lamp_delta[1 << j]
        return init

    def potential(self, lamps):
        return sum(self.h[v] for v in indices(lamps))

    def explore(self, init):
        # Each bit t in the three words asserts reachability in exactly t steps.
        # Separate words encode arbitrary scheduling, nearest (smallest vertex
        # breaks ties) and farthest (all possible ways to break ties).
        height = self.potential(init)
        buckets = [defaultdict(lambda: [0, 0, 0]) for _ in range(height + 1)]
        buckets[height][0] = [1, 1, 1]
        states = {}
        for h in range(height, -1, -1):
            for f, words in buckets[h].items():
                free, near, far = words
                assert f not in states
                states[f] = free
                lamps = self.flip(init, f)
                assert h == self.potential(lamps)
                minimum = (free & -free).bit_length() - 1
                assert free == sum(1 << x for x in range(minimum, height - h + 1, 2))
                assert free.bit_length() == height - h + 1
                assert not near or near == 1 << (height - h)
                assert far.bit_length() <= self.n + 1
                if lamps:
                    vs = sorted(indices(lamps), key=self.h.__getitem__)
                    top = self.h[vs[-1]]
                    for v in vs:
                        for bit, _ in self.moves[v]:
                            nxt = self.potential(lamps ^ self.lamp_delta[bit])
                            assert nxt < h
                            out = buckets[nxt][f ^ bit]
                            out[0] |= free << 1
                            if v == vs[0]:
                                out[1] |= near << 1
                            if self.h[v] == top:
                                out[2] |= far << 1
        ends = buckets[0]
        assert ends and all(a[1] == 1 << height for a in ends.values())
        assert all(bool(f & self.out) == bool(init.bit_count() % 2) for f in ends)
        return states, ends

    def split_paths(self, init):
        # Generate the possible footprints of each individual lamp, then xor.
        tails = [[] for _ in range(self.n + 1)]
        tails[self.n] = [0]
        for v in sorted(range(self.n), key=self.h.__getitem__):
            tails[v] = [edge ^ rest for edge, w in self.moves[v] for rest in tails[w]]
        results, active = {0}, 0
        for v in indices(init):
            results = {f ^ route for f in results for route in tails[v]}
            for route in tails[v]:
                active |= route
        return results, active & self.mask

    def check_transport(self, init, states, stats):
        # Independent minimum-cost criterion for arbitrary complete targets.
        # Expand positive imbalances into unit slots and negative imbalances into
        # demands. A slot u can supply v exactly when a descending route exists.
        # Such a route always costs h[u]-h[v]. Find a minimum assignment by a
        # subset recursion; no min-cost flow implementation is reused.
        @lru_cache(None)
        def matching(supply, demand):
            if not demand:
                return 0
            if len(demand) > len(supply):
                return None
            v = demand[0]
            opts = []
            for i, u in enumerate(supply):
                if v in self.desc[u]:
                    rest = matching(supply[:i] + supply[i+1:], demand[1:])
                    if rest is not None:
                        opts.append(self.h[u] - self.h[v] + rest)
            return min(opts, default=None)

        for f in submasks(self.mask | self.out):
            goal = self.flip(init, f)
            r = [((init >> v) & 1) - ((goal >> v) & 1) for v in range(self.n)]
            for v, row in enumerate(self.moves):
                for edge, w in row:
                    if edge & f:
                        r[v] -= 1
                        if w != self.n:
                            r[w] += 1
            assert all(x % 2 == 0 for x in r)
            poss = tuple(v for v, x in enumerate(r) for _ in range(x // 2))
            negs = tuple(v for v, x in enumerate(r) for _ in range(-x // 2))
            optimum = matching(poss, negs)
            assert (optimum is None) == (f not in states), (self.pairs, init, f)
            stats["full_state_tests"] += 1
            if optimum is not None:
                actual = (states[f] & -states[f]).bit_length() - 1
                assert actual == f.bit_count() + 2 * optimum
                stats["reachable_full_states"] += 1
                stats["reachable_nonterminal"] += int(bool(goal))
                stats["extra_pairs_necessary"] += int(optimum > 0)
            elif not goal:
                stats["self_consistent_but_unreachable"] += 1
        matching.cache_clear()

    def inspect(self, stats):
        def cycle_dim(bits):
            return bits.bit_count() - rank(self.lamp_delta[1 << i] for i in indices(bits))
        cycle_dim = lru_cache(None)(cycle_dim)
        stats["graphs"] += 1
        for init in range(1 << self.n):
            states, ends = self.explore(init)
            expected, active = self.split_paths(init)
            assert set(ends) == expected
            self.check_transport(init, states, stats)
            assert len(ends) <= 1 << (self.mask.bit_count() + 1 - self.n)
            stats["starts"] += 1
            stats["terminal_pairs"] += len(ends)
            base = min(ends)
            for s in submasks(active):
                dim = rank((f ^ base) & s for f in ends)
                assert dim + cycle_dim(active ^ s) == cycle_dim(active)
                stats["projected_dimension_checks"] += 1
            stats["triangular_tight"] += int(self.potential(init) == self.n*(self.n+1)//2)
        cycle_dim.cache_clear()


def scan_graphs():
    for nmax, maxmultiplicity in ((5, 1), (4, 2)):
        stats = Counter()
        for n in range(1, nmax + 1):
            pairs = tuple(combinations(range(n), 2))
            for counts in product(range(maxmultiplicity + 1), repeat=len(pairs)):
                if maxmultiplicity == 2 and 2 not in counts:
                    continue
                edges = [p for p, count in zip(pairs, counts) for _ in range(count)]
                if rank(1 << u | 1 << v for u, v in edges) != n-1:
                    continue
                Graph(n, edges).inspect(stats)
        print("graph scan", nmax, maxmultiplicity, dict(stats), flush=True)


def check_label_matching():
    # Three constrained labels 0..2 and one wildcard 3. All unordered multisets
    # of up to four nonempty option rows, all integral minima of sum <= m.
    @lru_cache(None)
    def perfect(rows, demands):
        if not rows:
            return not demands
        if len(demands) > len(rows):
            return False
        source = rows[0]
        if demands:
            for i, row in enumerate(rows):
                if row & (1 << demands[0]) and perfect(rows[:i] + rows[i+1:], demands[1:]):
                    return True
        else:
            for j in range(1, len(rows)):
                if source & rows[j] and perfect(rows[1:j] + rows[j+1:], ()):
                    return True
        return False

    count = accepted = 0
    for m in range(5):
        for rows in combinations_with_replacement(range(1, 16), m):
            attainable = set()
            for choice in product(*(tuple(indices(x)) for x in rows)):
                counts = tuple(choice.count(label) for label in range(3))
                for need in product(*(range(k, -1, -2) for k in counts)):
                    attainable.add(need)
            for need in product(range(m+1), repeat=3):
                if sum(need) > m:
                    continue
                demands = tuple(label for label, x in enumerate(need) for _ in range(x))
                if (m - len(demands)) % 2:
                    demands += (3,)
                ok = perfect(rows, demands)
                assert ok == (need in attainable)
                count += 1
                accepted += ok
    print("matching-label tests", count, "satisfiable", accepted, flush=True)


def check_tables():
    # Count perfect matchings by permutations. Independently enumerate complete
    # sign tables by all choices of the length-two source-to-port paths.
    for q in range(1, 5):
        perms = tuple(permutations(range(q)))
        report = Counter()
        for rows in product(range(1 << q), repeat=q):
            matchings = {p for p in perms if all(rows[x] >> y & 1 for x, y in enumerate(p))}
            tables = set()
            for choice in product(*(tuple(indices(x)) for x in rows)):
                upper = sum(1 << (x*q+y) for x, y in enumerate(choice))
                lower = sum((choice.count(y) % 2) << y for y in range(q))
                if lower == (1 << q) - 1:
                    tables.add((upper, lower, q % 2))
            assert {tuple(((top >> (x*q)) & ((1 << q)-1)).bit_length()-1
                          for x in range(q)) for top, _, _ in tables} == matchings
            assert len(tables) == len(matchings)
            report["matrices"] += 1
            report["perfect_matchings"] += len(tables)
            report["zero_rows"] += int(0 in rows)
            if 0 not in rows and q <= 3:
                edges = [(q+x+1,y+1) for x in range(q) for y in indices(rows[x])]
                lower = [(y+1,0) for y in range(q)]
                g = Graph(2*q+1, edges + lower)
                _, actual = g.explore(((1 << q) - 1) << (q+1))
                target = ((1 << q) - 1) << len(edges)
                accepted = {f for f in actual if (f & target) == target}
                encoded = {sum(1 << edges.index((q+x+1,y+1)) for x,y in enumerate(p))
                           | target | ((q % 2)*g.out) for p in matchings}
                assert accepted == encoded
                report["also_stepped"] += 1
        print("bipartite", q, dict(report), flush=True)


def check_gadget():
    # Enumerate every q=2 catalogue covering X,Y. For mixed signs, each token
    # chooses an incident team and one of two branches. For all-negative pins,
    # add one compulsory token per team and test each collector's parity supply.
    q = 2
    teams = list(product(range(q), repeat=3))
    old = {(0,0,0), (0,1,1), (1,0,1), (1,1,0)}
    stats = Counter()
    for mask in range(1 << len(teams)):
        ts = [teams[i] for i in indices(mask)]
        rows = [[i for i,t in enumerate(ts) if t[a] == x] for a in range(2) for x in range(q)]
        if not all(rows):
            continue
        perfect = {tuple(sorted([i,j])) for i,j in combinations(range(len(ts)),2)
                   if all(ts[i][a] != ts[j][a] for a in range(3))}
        mixed, negative = set(), set()
        for chosen in product(*rows):
            hits = tuple(chosen.count(i) for i in range(len(ts)))
            if any(h % 2 for h in hits):
                continue
            relevant = tuple(i for i,h in enumerate(hits) if h == 2)
            for relays in product(range(2), repeat=len(chosen)):
                destinations = [(ts[i][2],r) for i,r in zip(chosen,relays)]
                if all(destinations.count(pair) % 2 for pair in product(range(q),range(2))):
                    mixed.add(relevant)
            if all(sum(1+hits[i] for i,t in enumerate(ts) if t[2] == z)
                   >= 2 + sum(t[2] == z for t in ts) for z in range(q)):
                negative.add(relevant)
        assert perfect == mixed == negative
        stats["xy_covered"] += 1
        stats["xyz_covered"] += int(len({t[2] for t in ts}) == q)
        stats["satisfiable"] += int(bool(perfect))
        stats["matchings"] += len(perfect)
        if set(ts) in (old, old | {(1,1,1)}):
            # No pruning. Recompute all flips / possible lengths from scratch.
            for parallel in (False, True):
                edges = []
                fan, via = 0, 0
                for z in range(q):
                    for r in range(2):
                        fan |= 1 << len(edges)
                        if parallel:
                            edges.append((5+z,0))
                        else:
                            p = 7 + 2*z + r
                            edges.extend([(5+z,p),(p,0)])
                base = 7 if parallel else 11
                for i, (x,y,z) in enumerate(ts):
                    edges.extend([(1+x,base+i),(3+y,base+i)])
                    via |= 1 << len(edges)
                    edges.append((base+i,5+z))
                g = Graph(base+len(ts),edges)
                states, ends = g.explore(30)
                eligible = [words for f,words in ends.items() if f & (fan | via) == fan]
                assert len(eligible) == len(perfect)
                assert any(f & (fan | via) == fan for f in states) == bool(perfect)
                minimum = 12 if parallel else 16
                for free, near, _ in eligible:
                    assert list(indices(free)) == list(range(minimum,minimum+5,2))
                    assert list(indices(near)) == [minimum+4]
                print("three-way example", len(ts), "parallel" if parallel else "simple",
                      "states", len(states), "terminals", len(ends), "qualified",
                      [(list(indices(f)),list(indices(b))) for f,b,_ in eligible], flush=True)
    print("three-way catalogues", dict(stats), flush=True)


def examples():
    g = Graph(4,[(3,2),(3,1),(2,0),(1,0)])  # S=3 L=2 R=1 D=0
    _, ends = g.explore(10)
    assert set(ends) == {2,13}
    print("diamond bit order SL SR LD RD out, (free, nearest, farthest)",
          {f: [list(indices(x)) for x in paths] for f,paths in ends.items()})
    g = Graph(6,[(5,4),(4,3),(3,1),(3,2),(1,0),(2,0)])
    states, ends = g.explore(48)
    assert list(indices(ends[61][0])) == [7,9]
    print("P-W-S, five changed wires, lengths", list(indices(ends[61][0])))
    for b, sources in ((2,1),(3,1),(3,2),(4,3),(5,4),(6,5)):
        answers = {0}
        for _ in range(sources):
            answers = {v ^ w for v in answers for w in (0, *(1 << j for j in range(b)))}
        assert answers == {x for x in range(1 << b) if x.bit_count() <= sources}
        print("observed", b, "sources", sources, "patterns", len(answers),
              "first b-1 all ones possible", ((1 << (b-1))-1) in answers)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    examples()
    check_gadget()
    check_tables()
    check_label_matching()
    scan_graphs()
    print("All assertions passed. Finite samples only.")
