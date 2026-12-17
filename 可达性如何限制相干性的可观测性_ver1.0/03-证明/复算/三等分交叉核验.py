"""独立核验戊 16–17 的三等分排除。只用标准库和 NumPy，不读取其他脚本。"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt

import numpy as np

if not __debug__:
    raise RuntimeError("核验必须开启断言，请勿使用 -O")

OLD = (0, 44, 104, 142)
LIMIT = 88
PRIME = 1_062_907
OMEGA = 662_797
SCALE = 1 << 32
# (x-1)^3 (x+2) (x^2+x-14)，最高次项在前。
TARGET = (1, 0, -18, 16, 45, -72, 28)


def difference(x, y):
    return tuple((a - b) % 3 for a, b in zip(x, y))


def balanced(v):
    return v.count(0) == v.count(1) == v.count(2) == 2


def check_old():
    # 首行、首列归零，不固定第二列。直接枚举其余三列的全部无序正交组合。
    words = [(0, *w) for w in product(range(3), repeat=5)]
    choices = [v for v in words if balanced(v)]
    triples = {
        triple for triple in combinations(choices, 3)
        if all(balanced(difference(x, y)) for x, y in combinations(triple, 2))
    }
    base = [words[i] for i in OLD]
    assert tuple(base[1:]) in triples
    orbit = set()
    for first in base:
        # 换首列、逐行归零，然后任选行序，逐列消去新的首行。
        residual = [difference(v, first) for v in base if v != first]
        for order in permutations(range(6)):
            rows = [tuple((v[j] - v[order[0]]) % 3 for j in order) for v in residual]
            orbit.add(tuple(sorted(rows)))
    assert len(choices) == 30 and len(triples) == 120 and orbit == triples
    print("不固定第二列的正交旧表", len(triples), "全部与代表等价", OLD)
    return np.array(words, dtype=np.int64)


def completions(words):
    # 用字典序 a≤b≤c≤d 将每个可重复四元组唯一拆成 (a,b) 和 (c,d)。
    diff = (words[:, None, :] - words[None, :, :]) % 3
    x, y, z = [(diff == j).sum(axis=2) for j in range(3)]
    gram = 36 - 3 * (x*y + y*z + z*x)
    assert np.array_equal(gram[np.ix_(OLD, OLD)], 36*np.eye(4, dtype=np.int64))
    cost = gram[list(OLD)].sum(axis=0)
    a, b = np.array(list(combinations_with_replacement(range(len(words)), 2))).T
    pair_cost = cost[a] + cost[b] + gram[a, b]
    order = np.argsort(pair_cost)
    sorted_cost = pair_cost[order]
    kept = []
    below84 = 0
    for i, j, left in zip(a, b, pair_cost):
        # 暂时不算两对之间的四个非负交叉项，只删必定不满足 J<88 的右对。
        if left >= LIMIT:
            continue
        idx = order[:np.searchsorted(sorted_cost, LIMIT - left)]
        idx = idx[a[idx] >= j]
        c, d = a[idx], b[idx]
        total = (left + pair_cost[idx] + gram[i, c] + gram[i, d]
                 + gram[j, c] + gram[j, d])
        below84 += np.count_nonzero(total < 84)
        ok = np.flatnonzero(total < LIMIT)
        if len(ok):
            kept.append(np.column_stack((np.full(len(ok), i), np.full(len(ok), j),
                                         c[ok], d[ok])))
    result = np.vstack(kept)
    codes = result @ np.array([243**3, 243**2, 243, 1], dtype=np.int64)
    assert np.all(np.diff(result, axis=1) >= 0)
    assert len(np.unique(codes)) == len(result) == 666_033
    assert below84 == 149_532
    print("多重集总数", comb(246, 4), "J<84", below84, "J<88", len(result))
    return result


def check_modulus():
    p = PRIME
    assert all(p % divisor for divisor in range(2, isqrt(p) + 1))
    assert (OMEGA**2 + OMEGA + 1) % p == 0 and OMEGA % p != 1
    # F 的特征系数在 Z[ω] 中且为实数，故为整数。
    # tr(F²)=2(J-48)<80，故 |λ|<9。一次模 p 足以唯一还原有符号系数。
    assert 2 * (LIMIT - 48) < 9**2
    assert 2 * max(comb(6, k) * 9**k for k in range(7)) < p
    assert 8 * p**2 < 2**63


def charpoly_batch(columns):
    # 在 F_p 中以 ω→OMEGA 代入，复共轭对应指数取反。
    p = PRIME
    roots = np.array([1, OMEGA, OMEGA**2 % p], dtype=np.int64)
    identity = np.eye(6, dtype=np.int64)
    f = (roots[columns].transpose(0, 2, 1) @ roots[(-columns) % 3] - 8*identity) % p
    v = identity
    coeffs = [np.ones(len(columns), dtype=np.int64)]
    # Faddeev–LeVerrier 递推，全程只乘 6 阶整数矩阵并取模。
    for i in range(1, 7):
        fv = (f @ v) % p
        coeff = ((-pow(i, -1, p)) * np.trace(fv, axis1=1, axis2=2)) % p
        v = (fv + identity[None, :, :] * coeff[:, None, None]) % p
        signed = ((coeff + p//2) % p) - p//2
        assert np.all(abs(signed) <= comb(6, i) * 9**i)
        coeffs.append(signed)
    assert not np.any(v)
    return np.column_stack(coeffs)


def histogram(words, extra):
    check_modulus()
    hist = Counter()
    for start in range(0, len(extra), 5000):
        right = extra[start:start+5000]
        indices = np.hstack((np.tile(OLD, (len(right), 1)), right))
        polys = charpoly_batch(words[indices])
        keys, counts = np.unique(polys, axis=0, return_counts=True)
        hist.update({tuple(map(int, poly)): int(n) for poly, n in zip(keys, counts)})
    assert len(hist) == 530 and sum(hist.values()) == len(extra)
    print("模素数", PRIME, "三次单位根", OMEGA, "特征多项式种数", len(hist))
    return hist


def count_above(poly, cut):
    # 平移后的系数属于 SCALE^6 P((x+cut)/SCALE)，用逐次综合除法求出。
    a = [v * SCALE**i for i, v in enumerate(poly)]
    for end in range(6, 0, -1):
        for j in range(1, end + 1):
            a[j] += cut * a[j-1]
    # Hermitian 矩阵的根全部实，笛卡尔符号变化数恰等于正根数，计重数。
    # 对 P(x) 与 P(-x) 的符号变化上界求和，至多是除去零根后的次数。
    signs = [v > 0 for v in a if v]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def bracket(poly):
    low = high = 0
    for rank in range(count_above(poly, 0)):
        a, b = 0, 9*SCALE
        while b - a > 1:
            mid = (a + b) // 2
            if count_above(poly, mid) > rank:
                a = mid
            else:
                b = mid
        low += a
        high += b
    return Fraction(low, SCALE), Fraction(high, SCALE)


def digest(hist):
    import hashlib
    raw=''.join(','.join(map(str,p))+':'+str(n)+'\n' for p,n in sorted(hist.items()))
    value=hashlib.sha256(raw.encode('ascii')).hexdigest()
    print('多项式与重数摘要',value)
    return value

def certify(hist):
    assert digest(hist)=='2dbf46f9a3864ba66a05747cbc456b082463e25e9e04384c8b1c26c9b5ee420e'
    result = sorted((*bracket(poly), poly, count) for poly, count in hist.items())
    lower, upper, poly, count = result[0]
    assert poly == TARGET and count == 30
    assert Fraction(1575, 251) < lower <= upper < Fraction(251, 40)
    assert upper < result[1][0] and result[1][0] > Fraction(2030, 297)
    # 最小多项式的正谱和是 (5+√57)/2。跳过的 J≥88 均有 g²≥40。
    assert lower > 6 and upper**2 < LIMIT - 48
    print("最低组多项式", poly, "补列多重集数", count)
    print("最低组正谱和区间", lower, upper)
    print("其余 529 组的最小下界", result[1][0])


def witness(words):
    rows = ("00000000", "00112222", "01022201", "01202110", "02121210", "02211001")
    columns = np.array([[int(v) for v in col] for col in zip(*rows)], dtype=np.int64)
    assert np.array_equal(columns[:4], words[list(OLD)])
    def dot2(x,y):
        r=difference(x,y)
        return 36-3*(r.count(0)*r.count(1)+r.count(1)*r.count(2)+r.count(0)*r.count(2))
    assert sum(dot2(a,b) for a,b in combinations(map(tuple,columns.tolist()),2))<LIMIT
    assert tuple(charpoly_batch(columns[None, :, :])[0]) == TARGET
    print("正文中旧列正交的达界表核验通过")


if __name__ == "__main__":
    words = check_old()
    extra = completions(words)
    certify(histogram(words, extra))
    witness(words)
    print("OK")