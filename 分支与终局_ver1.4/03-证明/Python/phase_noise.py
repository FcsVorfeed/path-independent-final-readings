"""Exact checks of phase noise after parity-network correction, Python 3.10+.

No files or external dependencies are needed for the default checks.
The direct matrix calculation, X readout and cycle-space calculation use
integer numerators. Characteristic polynomials verify all eigenvalues,
including multiplicities, without invoking floating-point diagonalization.
Optional --numpy also checks larger random examples by direct eigvalsh.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import random
import sys


RATES = (F(0), F(1, 4), F(1, 2), F(3, 4), F(1))


def character(x, y):
    return 1 - 2*((x & y).bit_count() % 2)


def subsets(mask):
    word = mask
    while True:
        yield word
        if word == 0:
            break
        word = (word-1) & mask


def connected(n, edges):
    reached = {0}
    for _ in range(n):
        for u, v in edges:
            if u in reached or v in reached:
                reached.update((u, v))
    return len(reached) == n


def incidence_words(n, edges, port, inputs):
    """Enumerate the full affine solution set, with outlet in the highest bit."""
    rows = [sum(1 << j for j, edge in enumerate(edges) if v in edge)
            + ((1 << len(edges)) if v == port else 0) for v in range(n)]
    good = [x for x in range(2 << len(edges))
            if all((x & r).bit_count() % 2 == (inputs >> v) & 1
                   for v, r in enumerate(rows))]
    assert len(good) == 1 << (len(edges)+1-n)
    return good


def cycles(edges, seen):
    """Fundamental cycles from a spanning forest, then all binary sums in basis order."""
    paths = defaultdict(list)
    words, basis = [0], []
    for i, (u, v) in enumerate(edges):
        if not ((seen >> i) & 1):
            continue
        stack = [(u, 0)]
        while stack:
            x, path = stack.pop()
            if x == v:
                cycle = path | (1 << i)
                basis.append(cycle)
                words += [y ^ cycle for y in words]
                break
            for w, bit in paths[x]:
                if not (path & bit):
                    stack.append((w, path | bit))
        else:
            paths[u].append((v, 1 << i))
            paths[v].append((u, 1 << i))
    assert len(set(words)) == 1 << len(basis)
    return basis, words


def label(basis, word):
    return sum(((word & c).bit_count() % 2) << j for j, c in enumerate(basis))


def charpoly(matrix):
    """Coefficients of det(tI-M) by Newton identities, using exact integers."""
    n = len(matrix)
    cols = list(zip(*matrix))
    power = matrix
    traces = [0]
    coeff = [1]
    for k in range(1, n+1):
        traces.append(sum(power[i][i] for i in range(n)))
        value = -sum(coeff[k-j]*traces[j] for j in range(1, k+1))
        assert value % k == 0
        coeff.append(value // k)
        if k != n:
            power = [[sum(a*b for a, b in zip(row, col)) for col in cols] for row in power]
    return coeff


def polynomial_from_roots(roots):
    p = [1]
    for root in roots:
        p = [x-root*y for x, y in zip(p+[0], [0]+p)]
    return p


def verify(words, edges, seen, p):
    """Compare the reduced matrix, X histogram, direct errors and Fourier prediction."""
    a, b = p.numerator, p.denominator
    d = seen.bit_count()
    den = b**d
    errors = {e: a**e.bit_count() * (b-a)**(d-e.bit_count()) for e in subsets(seen)}
    assert sum(errors.values()) == den

    # Direct partial trace before the noise. Equal invisible bits are required.
    # A is the coherent output. Its diagonal is the mixture B.
    visible = sorted({x & seen for x in words})
    size = len(visible)
    mult = Counter((x & seen, y & seen) for x in words for y in words
                   if (x & ~seen) == (y & ~seen))
    assert sum(mult[x, x] for x in visible) == len(words)
    # Apply every signed conjugation Z^e to the surviving off-diagonal pairs.
    # Matrix entries have common denominator len(words)*den.
    signed = {u ^ v for u, v in mult if u != v}
    factors = {z: sum(w * character(e, z) for e, w in errors.items()) for z in signed}
    delta = [[mult[u, v]*factors.get(u ^ v, 0) for v in visible] for u in visible]
    direct_poly = charpoly(delta)

    # Independently compute P on the dual using the probability of each error.
    basis, space = cycles(edges, seen)
    g = len(space)
    hist = [0]*g
    for e, weight in errors.items():
        hist[label(basis, e)] += weight
    # Inverse transform of E[product along cycle] = (1-2p)^length.
    for t, count in enumerate(hist):
        value = sum(character(t, i)*(b-2*a)**c.bit_count()*b**(d-c.bit_count())
                    for i, c in enumerate(space))
        assert value == g*count
    assert size % g == 0 and len(words) % size == 0
    # Predicted eigenvalues of A-B, including repetitions for every visible block.
    roots = [(g*h-den)*(len(words)//size) for h in hist] * (size//g)
    assert direct_poly == polynomial_from_roots(roots)
    distance = F(sum(abs(t) for t in roots), 2*len(words)*den)
    assert distance == F(sum(abs(g*h-den) for h in hist), 2*g*den)

    # Explicit X-basis measurement of the reduced matrices, without testing only
    # the all-plus event. B contributes len(words)*den to every outcome.
    base = len(words)*den
    variation = 0
    for r in subsets(seen):
        offset = sum(delta[i][j]*character(r, u ^ v)
                     for i, u in enumerate(visible) for j, v in enumerate(visible))
        assert base + offset == len(words)*g*hist[label(basis, r)]
        variation += abs(offset)
    assert F(variation, 2*base*(1 << d)) == distance
    if g == 1:
        assert distance == 0
    if g == 2:
        assert distance == abs(1-2*p)**space[1].bit_count()/2
    if p == F(1, 2):
        assert distance == 0
    if p in (0, 1):
        assert distance == 1-F(1, g)
    return distance, tuple(F(h, den) for h in hist)


def exact_tests():
    graphs = cuts = 0
    ranks = Counter()
    for n in range(1, 5):
        candidates = list(combinations(range(n), 2))
        for mask in range(1 << len(candidates)):
            edges = tuple(e for j, e in enumerate(candidates) if mask >> j & 1)
            if not connected(n, edges):
                continue
            # One fixed input and port per labelled graph. Every visible subset.
            words = incidence_words(n, edges, n-1, mask % (1 << n))
            graphs += 1
            for seen in range(1 << len(edges)):
                results = [verify(words, edges, seen, p) for p in RATES]
                distances = [pair[0] for pair in results]
                assert distances == distances[::-1]
                ranks[len(results[0][1]).bit_length()-1] += 1
                cuts += 1
    print(f"Exact spectra, noise and X readout: {graphs} graphs, {cuts} subsets x {len(RATES)} rates = {cuts*len(RATES)} cases")
    print("Subsets by cycle dimension:", dict(sorted(ranks.items())))

    theta = ((0,1), (1,4), (0,2), (2,4), (0,3), (3,4))
    words = incidence_words(5, theta, 4, 1)
    for p in RATES + (F(1, 7), F(2, 5), F(9, 10)):
        d, hist = verify(words, theta, 63, p)
        bias = (1-2*p)**4
        assert d == 3*bias/4
        assert hist == ((1+3*bias)/4,) + ((1-bias)/4,)*3
        e0, e1, e01 = (sum(h*character(j, mask) for j, h in enumerate(hist))
                       for mask in (1, 2, 3))
        assert e01 - e0*e1 == bias - bias*bias
    print("K2,3: D=3*(1-2p)^4/4, overlapping cycle covariance a^4-a^8 for a=1-2p (8 rates)")

    # Two edge-disjoint cycles share a vertex. The optimum accepts TWO labels.
    pair = ((0,1), (1,2), (2,0), (0,3), (3,4), (4,5), (5,0))
    d, hist = verify(incidence_words(6, pair, 5, 1), pair, 127, F(1,4))
    assert d == F(1,16)
    assert hist[0] == F(153,512) and hist[2] == F(135,512)
    assert hist[0] - F(1,4) == F(25,512) < d
    print("Triangle + square, p=1/4: optimal D=1/16; all-plus decision alone attains 25/512")


def numpy_tests():
    import numpy as np
    rng = random.Random(810241)
    peak = 0.0
    ranks = set()

    def pack(x, indices):
        return sum(((x>>j)&1)<<i for i,j in enumerate(indices))

    for _ in range(600):
        n = rng.randint(1,7)
        edges = [(i, rng.randrange(i)) for i in range(1,n)]
        if n > 1:
            edges.extend(tuple(rng.sample(range(n),2)) for _ in range(rng.randint(0,10-len(edges))))
        m = len(edges)
        words = incidence_words(n, edges, rng.randrange(n), rng.randrange(2**n))
        selected = rng.sample(range(m), rng.randint(0,min(m,7)))
        rest = [j for j in range(m+1) if j not in selected]
        amp = np.zeros((2**len(selected), 2**len(rest)))
        for word in words:
            amp[pack(word, selected), pack(word, rest)] = 1
        rho = amp@amp.T/len(words)
        mix = np.diag(np.diag(rho))
        seen = sum(1 << j for j in selected)
        basis, space = cycles(edges, seen)
        ranks.add(len(basis))
        distances = np.array([[(i^j).bit_count() for j in range(len(rho))] for i in range(len(rho))])
        for p in (0., 0.2, 0.75):
            observed = sum(abs(np.linalg.eigvalsh(rho*(1-2*p)**distances-mix)))/2
            hist = np.zeros(len(space))
            for error in subsets(seen):
                hist[label(basis,error)] += p**error.bit_count()*(1-p)**(len(selected)-error.bit_count())
            expected = sum(abs(hist-1/len(space)))/2
            peak = max(peak, abs(observed-expected))
            assert abs(observed-expected) < 5e-13
    print(f"Optional NumPy eigvalsh: 600 graphs/subsets x 3 rates, k={sorted(ranks)}, max error {peak:.3g}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--numpy", action="store_true", help="Also diagonalize larger examples with NumPy")
    parser.add_argument("--pylib", type=Path, help="Optional directory containing NumPy")
    args = parser.parse_args()
    exact_tests()
    if args.numpy:
        if args.pylib:
            sys.path.insert(0, str(args.pylib.resolve(strict=True)))
        numpy_tests()
