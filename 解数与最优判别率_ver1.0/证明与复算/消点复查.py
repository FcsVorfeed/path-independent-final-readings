"""按颜色逐个消点，直接从接线表重算最优率。只用 Python 标准库。

在本目录运行 python -B -X utf8 消点复查.py
仅调用同目录接线.py 的 calibrate 取得候选边。不读取返回的推导参数，
也不调用其 rank 或 expected。适用于每色独立公平二选一的模型。
算法按连通分区合并相同状态，最坏情形的状态数仍可指数增长。
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

from 接线 import calibrate

if not __debug__:
    raise RuntimeError("请勿关闭断言")


def eliminate(pairs):
    """返回精确判别率、按圈秩分组的选边计数、最多同时保留的状态数。"""
    r = len(pairs)
    # 必须考虑两条候选边。点在任何剩余颜色里都不再出现时才可消去。
    last = {v: i for i, pair in enumerate(pairs) for edge in pair for v in edge}
    # 键为（仍会出现的顶点的连通分区，累计圈秩），值为独立编号的选法数。
    # 省略单点分量，因为与其余活动点无连通关系。累计圈秩不能丢。
    cur = Counter({((), 0): 1})
    peak = 1
    for i, pair in enumerate(pairs):
        assert len(pair) == 2
        nxt = Counter()
        for (partition, k), count in cur.items():
            blocks = [set(c) for c in partition]
            # 即使两根边的端点相同，也分别累加一次。
            for a, b in pair:
                assert a != b
                left = next((z for z in blocks if a in z), {a})
                right = next((z for z in blocks if b in z), {b})
                # 两端已连通时新生一个独立圈，否则只合并两个分量。
                rank_after = k + int(left == right)
                merged = [z for z in blocks if z != left and z != right]
                merged.append(left | right)
                # 先合并再删除旧点，经过旧点的连通关系仍然保留。
                reduced = []
                for block in merged:
                    live = tuple(sorted(v for v in block if last[v] > i))
                    if len(live) > 1:
                        reduced.append(live)
                key = tuple(sorted(reduced)), rank_after
                nxt[key] += count
        assert sum(nxt.values()) == 1 << (i + 1)
        peak = max(peak, len(nxt))
        cur = nxt
    assert all(not part for part, _ in cur)
    hist = {k: count for (_, k), count in cur.items()}
    assert sum(hist.values()) == 1 << r
    # 条件成功率为 1 - 2^(-k-1)。分母 2^r 来自等概率的选边。
    success = 1 - sum(Q(count, 1 << (r + k + 1)) for k, count in hist.items())
    return success, hist, peak


def count_solutions(n, clauses):
    """只为事后验证枚举原公式的赋值。空合取为真，空子句为假。"""
    return sum(
        all(any(bits[abs(t) - 1] == (t > 0) for t in clause) for clause in clauses)
        for bits in product((0, 1), repeat=n)
    )


def main():
    formulas = [
        (1, []),
        (1, [()]),
        (2, [(1, 2), (-1, 2)]),
        (3, [(1, 2, 3)]),
        (3, [(1, -1, 2), (-1, 3)]),
    ]
    thresholds = [
        Q(5, 8), Q(2, 3), Q(7, 8), Q(3, 4), Q(751, 1000), Q(12, 13),
        Q(127, 128), Q(1, 2) + Q(1, 2**127), 1 - Q(1, 2**129),
        Q(3, 4) + Q(1, 2**126), Q(3, 4) - Q(1, 2**120),
    ]
    print("整图消点，所有计算均为整数与有理数")
    for i, tau in enumerate(thresholds, 1):
        print(f"门槛 {i} = {tau}")
    print("各行依次给出门槛编号、T、颜色数、圈秩上限 K、实际最小/最大圈秩、峰值状态数、精确 P₁、比较结果")
    comparisons = Counter()
    largest = 0
    for n, clauses in formulas:
        s = count_solutions(n, clauses)
        print(f"变量数 {n}，子句 {clauses}，枚举解数 {s}")
        # 只用解数来选取边界测试用的 T，实际接线不接收 s。
        targets = sorted({0, s, 1 << n, max(0, s - 1), min(1 << n, s + 1)})
        for i, tau in enumerate(thresholds, 1):
            # K = floor(log₂(1/(1-τ)))。用整数位数避免浮点误判边界。
            K = (tau.denominator // (tau.denominator - tau.numerator)).bit_length() - 1
            dyadic = tau.denominator.bit_count() == 1
            for T in targets:
                g, _ = calibrate(n, clauses, T, tau)
                r = len(g.pairs)
                assert g.ctr == list(range(r))
                p, hist, peak = eliminate(g.pairs)
                case = n, clauses, T, tau, p, hist
                assert max(hist) <= K, case
                assert (p > tau) == (s > T), case
                assert (p == tau) == (dyadic and s == T), case
                cmp = ">" if p > tau else "=" if p == tau else "<"
                print(i, T, r, K, min(hist), max(hist), peak, p, cmp)
                comparisons[cmp] += 1
                largest = max(largest, r)
    total = sum(comparisons.values())
    assert total == 220 and largest == 330
    print(f"通过 {total} 组整图，最多 {largest} 色。严格高于 {comparisons['>']} 组，"
          f"恰好相等 {comparisons['=']} 组，严格低于 {comparisons['<']} 组。")
    print("OK")


if __name__ == "__main__":
    main()
