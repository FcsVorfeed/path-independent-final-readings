"""有限维开放系统的统一收敛检查。附录 G。
只用标准库。输入为一列动作，每个动作是若干 (正有理权重 w, 实有理矩阵 M)。
真正的 Kraus 算符是 sqrt(w)*M。希尔伯特空间可取复数域。
前 r 个坐标张成目标空间。所有动作都必须保迹并保持该空间。
程序对所有初态和所有不读取环境记录的动作序列作判断。
子空间用齐次方程行空间的最简行阶梯形表示。无浮点容差、无任意步数上限。
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from collections import Counter


def eye(d):
    return tuple(tuple(int(i == j) for i in range(d)) for j in range(d))


def columns(a):
    return tuple(zip(*a))


def mul(a, b):
    cols = columns(b)
    return tuple(tuple(sum(x*y for x, y in zip(v, w) if x and y)
                       for w in cols) for v in a)


def linear(terms):
    terms = tuple(terms)
    d = len(terms[0][1])
    return tuple(tuple(sum(w*m[i][j] for w, m in terms)
                       for j in range(d)) for i in range(d))


def dual(action, effect):
    return linear((w, mul(columns(m), mul(effect, m))) for w, m in action)


def rref(rows, d):
    """Return canonical independent equations with the same common kernel."""
    a = [list(map(F, row)) for row in rows if any(row)]
    i = 0
    for j in range(d):
        pivot = next((k for k in range(i, len(a)) if a[k][j]), None)
        if pivot is None:
            continue
        a[pivot], a[i] = a[i], a[pivot]
        c = a[i][j]
        a[i] = [x/c for x in a[i]]
        for k in range(len(a)):
            if k != i and a[k][j]:
                f = a[k][j]
                a[k] = [x-f*y for x, y in zip(a[k], a[i])]
        i += 1
    return tuple(tuple(v) for v in a[:i])


@lru_cache(maxsize=8192)
def subset(v, w):
    """ker v contained in ker w. A larger row span means a smaller kernel."""
    return len(v) >= len(w) and rref(v+w, len(v[0])) == v


def maximal(family):
    distinct = set(family)
    return frozenset(v for v in distinct if not any(
        len(v) > len(w) and subset(v, w) for w in distinct))


@lru_cache(maxsize=8192)
def pre(action, v, r):
    d = len(v[0])
    return rref(eye(d)[:r] + tuple(row for _, m in action for row in mul(v, m)), d)


def validate(action, r):
    if not action:
        raise ValueError("empty Kraus representation")
    d = len(action[0][1])
    if type(r) is not int or not 0 < r <= d:
        raise ValueError("target dimension must be in 1..d")
    for w, m in action:
        if type(w) not in (int, F) or w <= 0:
            raise ValueError("positive rational weights required")
        if len(m) != d or any(len(row) != d for row in m):
            raise ValueError("matrix dimensions disagree")
        if any(type(x) not in (int, F) for row in m for x in row):
            raise ValueError("real rational matrices required")
        if any(m[i][j] for i in range(r, d) for j in range(r)):
            raise ValueError("target space is not invariant")
    if not preserves_trace(action, d):
        raise ValueError("trace is not preserved")
    return d


@lru_cache(maxsize=2048)
def preserves_trace(action, d):
    # Validate exact types before any equality-based cache lookup.
    return dual(action, eye(d)) == eye(d)


def prepare(actions, r):
    # The same data is traversed repeatedly. Never consume an iterable twice.
    actions = tuple(tuple((w, tuple(tuple(row) for row in m)) for w, m in act)
                    for act in actions)
    if not actions:
        raise ValueError("at least one channel required")
    dimensions = {validate(a, r) for a in actions}
    if len(dimensions) != 1:
        raise ValueError("channels must act on the same space")
    return actions, dimensions.pop()


def determinant(m):
    """Gaussian elimination over the rationals."""
    a = [list(map(F, row)) for row in m]
    d = len(a)
    det = F(1)
    for j in range(d):
        k = next((i for i in range(j, d) if a[i][j]), None)
        if k is None:
            return F(0)
        if k != j:
            a[k], a[j] = a[j], a[k]
            det = -det
        pivot = a[j][j]
        det *= pivot
        for i in range(j+1, d):
            if a[i][j]:
                f = a[i][j]/pivot
                a[i] = [x-f*y for x, y in zip(a[i], a[j])]
    return det


def bound(actions, length, r=1):
    """Certified upper bound on remaining failure fraction, for this block length.
    Optional exponential pass. A value of 1 means no uniform contraction at this length.
    """
    if type(length) is not int or length < 1:
        raise ValueError("Choose a positive integer block length")
    actions, d = prepare(actions, r)
    identity = eye(d)
    outside = ((0,)*d,)*r + identity[r:]
    c = F(0)
    for w in product(actions, repeat=length):
        b = outside
        for a in reversed(w):
            b = dual(a, b)
        # Eigenvalues of I-B in [0,1] imply det(I-B) <= 1 - max eig(B).
        det = determinant(linear([(1,identity),(-1,b)]))
        row_norm = max(sum(abs(x) for x in row) for row in b)
        c = max(c, min(1-det, row_norm))
    return c


def decide(actions, r=1):
    """Return (True, first block length with contraction, ()) or
    (False, fixed-point depth, a cycle of (action index, kernel equations)).
    A cycle keeps every state supported in its first subspace outside the target.
    """
    actions, d = prepare(actions, r)
    family = frozenset((eye(d)[:r],))
    length = 0
    while True:
        if all(len(v) == d for v in family):
            # With the entire space as target, every positive block contracts trivially.
            return True, max(1, length), ()
        causes = {pre(a, v, r): (i, v) for i, a in enumerate(actions) for v in sorted(family)}
        new = maximal(causes)
        assert all(any(subset(v, w) for w in family) for v in new)
        if family == new:
            v, indices, path = min(family), {}, []
            while v not in indices:
                indices[v] = len(path)
                i, w = causes[v]
                path.append((i, v))
                v = w
            cycle = tuple(path[indices[v]:])
            for (i, v), (_, w) in zip(cycle, cycle[1:] + cycle[:1]):
                assert len(v) < d and subset(v, pre(actions[i], w, r))
            return False, length, cycle
        family = new
        length += 1


def classical(outputs):
    """An absorbing classical transition as a channel. Coherences are discarded."""
    d = len(outputs)
    return tuple((1, tuple(tuple(int(i == dest and j == src) for j in range(d))
                           for i in range(d))) for src, dest in enumerate(outputs))


def classical_bound(actions):
    # Independent graph test. Track states from which some length-n walk avoids 0.
    unsafe = set(range(1, len(actions[0])))
    n = 0
    while unsafe:
        nxt = {v for v in unsafe if any(a[v] in unsafe for a in actions)}
        if nxt == unsafe:
            return None
        unsafe = nxt
        n += 1
    return max(n, 1)


def quantum_checks():
    # basis order g, a, b. Under choice 0 the surviving b branch returns to a.
    common = ((1, ((1,0,0),(0,0,0),(0,1,0))),
              (F(1,2), ((0,0,1),(0,0,0),(0,0,0))))
    a = common + ((F(1,2), ((0,0,0),(0,0,1),(0,0,0))),)
    b = common + ((F(1,4), ((0,0,0),(0,0,1),(0,0,1))),)
    outside = ((0,0,0),(0,1,0),(0,0,1))
    # With the input operator Q the dual gives the failure probability on any state.
    assert decide((a, b)) == (True, 2, ())
    assert [bound((a,b),n) for n in range(1,7)] == [F(1,2**(n//2)) for n in range(1,7)]
    for first, second in product((a, b), repeat=2):
        q1 = dual(first, outside)
        assert q1 == ((0,0,0),(0,1,0),(0,0,F(1,2)))
        q2 = dual(first,dual(second,outside))
        assert q2 == ((0,0,0),(0,F(1,2),0),(0,0,F(1,2) if first == a else F(3,8)))
    print("Damping: first contracting block = 2; all four two-step effects <= Q/2, sharp.")
    # No coordinate basis state can fully survive this single step, but |a>+|b> can.
    c = ((1, ((1,0,0),(0,0,0),(0,0,0))),
         (F(1,2), ((0,0,0),(0,0,0),(0,1,1))),
         (F(1,2), ((0,1,-1),(0,0,0),(0,0,0))))
    assert pre(c, eye(3)[:1], 1) == ((1,0,0),(0,1,-1))
    assert decide((c,)) == (True, 2, ())
    assert bound((c,),1) == 1 and bound((c,),2) == F(1,2)
    # Cross-check repeated preimages against exact word effects, no pruning.
    d0, d1 = classical((0,2,0)), classical((0,0,1))
    assert decide((d0,))[0] and decide((d1,))[0]
    decision, level, cycle = decide((d0, d1))
    assert not decision and len(cycle)==2 and {i for i, _ in cycle}=={0,1}
    assert all(bound((d0,d1),length)==1 for length in (1,2,3,4))
    print("Alternating escape: both constant actions converge; cycle length",len(cycle))
    count = 0
    for depth in range(1,5):
        for word in product((a,b,c,d0,d1), repeat=depth):
            v, effect = eye(3)[:1], outside
            for channel in reversed(word):
                v, effect = pre(channel, v, 1), dual(channel, effect)
            assert v == rref(linear([(1,eye(3)),(-1,effect)]),3)
            count += 1
    print("Survival kernels agree exactly with independent dual effects for",count,"words.")
    print("Certified contraction factors: first six lengths, noncoordinate and alternating checks passed.")
    identity=((1,eye(2)),)
    expected=decide((identity,))
    assert not expected[0] and decide(iter((identity,)))==expected
    assert decide([[(1, [[1,0],[0,1]])]])==expected
    rejects=0
    invalid = [
        ([[(1, ((0,1),(1,0)))]], 1),       # swaps the target and complement
        ([[(2, eye(2))]], 1),                # trace doubles
        ([[(1.0, eye(2))]], 1),              # prior exact identity must not mask this
        ([[(1, ((1.0,0),(0,1)))]], 1),
        ([identity], True), ([identity], 1.0), (iter(()), 1)
    ]
    for actions, r in invalid:
        try:
            decide(actions, r)
        except ValueError:
            rejects += 1
    assert rejects==len(invalid)
    assert decide((classical((0,1,1)),),2)==(True,1,())
    assert decide((classical((0,1)),),2)==(True,1,())
    print("Iterator/list agreement, rank 2 checks, 7 malformed inputs rejected.")


def tests():
    quantum_checks()
    counts=Counter()
    for d in range(1,5):
        maps = tuple((0,)+a for a in product(range(d),repeat=d-1))
        channels = {m: classical(m) for m in maps}
        for f,g in product(maps,repeat=2):
            yes, n, cycle = decide((channels[f],channels[g]))
            bound = classical_bound((f,g))
            assert yes == (bound is not None)
            if yes:
                assert bound==n
            else:
                assert cycle
            counts['converge' if yes else 'avoid']+=1
    print("Absorbing deterministic pairs, dimensions 1..4:",sum(counts.values()),dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    tests()
