"""核对最终同答、统一期限与永久区分。只使用 Python 标准库。

转移是有向关系，允许自环、停点和不可达状态。只在稳定性问题中
把停点补成自环。用布尔不动点与恰好 k 步前沿递推。
枚举的是带编号图的参数组合，各组之间有重叠。
"""
from collections import Counter
from itertools import product


def fixed(start, update):
    x = start
    while (nxt := update(x)) != x:
        x = nxt
    return x


def graph_checks(n):
    pts = frozenset(range(n))
    powers = [frozenset(i for i in pts if m >> i & 1) for m in range(1 << n)]
    questions = tuple(product((0, 1), repeat=3))
    figures = Counter()
    for rows in product(powers, repeat=n):
        figures['graphs'] += 1
        total = tuple(succ or frozenset({i}) for i, succ in enumerate(rows))

        def ax(A):  # 全部直接后继都在 A
            return frozenset(i for i in pts if total[i] <= A)

        def ex(A):  # 有一个直接后继在 A
            return pts - ax(pts - A)

        # 两点之间计算有限可达性，允许走零步。
        conn = {(i, j) for i in pts for j in rows[i]}
        for mid in pts:
            conn |= {(i, j) for i in pts for j in pts
                     if (i, mid) in conn and (mid, j) in conn}
        cyclic = frozenset(i for i in pts if (i, i) in conn or not rows[i])
        future = [frozenset({i}) | {j for j in pts if (i, j) in conn} for i in pts]

        # A FG p 为不存在一条无限路径无穷多次到达非 p。
        # E GF(!p) 用嵌套不动点 νZ. μY. ((!p ∧ EX Z) ∨ EX Y) 表示。
        # AF AG p 直接对 AG p 求必达的最小不动点。
        safe = {ok: fixed(pts, lambda x: ok & ax(x)) for ok in powers}
        eventual, cert = {}, {}
        for ok in powers:
            def buchi_next(z):
                goals = (pts - ok) & ex(z)
                return fixed(frozenset(), lambda y: goals | ex(y))
            eventual[ok] = pts - fixed(pts, buchi_next)
            cert[ok] = fixed(frozenset(), lambda y: safe[ok] | ax(y))
        for s in pts:
            on_loops = future[s] & cyclic
            after_loops = frozenset().union(*(future[u] for u in on_loops))
            # 以恰好 k 步的可能状态为新状态。有限幂集中的第一次重复
            # 定位周期，允许检查期限是否存在及最早是多少。
            front = frozenset({s})
            seq = []
            while front not in seq:
                seq.append(front)
                front = frozenset().union(*(total[u] for u in front))
            repeated = seq.index(front)
            indefinite = frozenset().union(*seq[repeated:])
            assert indefinite == after_loops
            for ok in powers:
                assert (s in eventual[ok]) == (on_loops <= ok)
                assert (s in cert[ok]) == (indefinite <= ok)
                if s in cert[ok]:
                    deadline = max((i + 1 for i, a in enumerate(seq) if not a <= ok), default=0)
                    assert deadline <= len(future[s]) - 1
                assert (s in safe[ok]) == (future[s] <= ok)
                # 每个二值读法只计一次，允许最终共同值为 0 或 1。
                weak = s in eventual[ok] or s in eventual[pts - ok]
                strong = s in cert[ok] or s in cert[pts - ok]
                assert weak or not strong
                figures['machines'] += 1
                figures['eventual'] += int(weak)
                figures['uniform'] += int(strong)
                figures['eventual_only'] += int(weak and not strong)
                figures['no_answer'] += int(not weak)

        # 直接枚举可见读数上的 8 个布尔函数。每题在每状态能否已定，
        # 由全后继不动点判断，不用读数集的交或差生成判据。
        for h in product(range(3), repeat=n):
            obs = [frozenset(h[i] for i in sub) for sub in future]
            by_q = []
            for q in questions:
                yes = frozenset(i for i in pts if q[h[i]])
                by_q.append((yes, safe[yes] | safe[pts - yes]))
            for s, t in product(pts, repeat=2):
                figures['all_pairs'] += 1
                figures['distinct_pairs'] += int(s != t)
                sep = any(s in marked and t in marked and (s in yes) != (t in yes)
                          for yes, marked in by_q)
                assert sep == obs[s].isdisjoint(obs[t])
                assert not sep or future[s].isdisjoint(future[t])
                figures['separated'] += int(sep)
                figures['hidden'] += int(not sep and future[s].isdisjoint(future[t]))
                if t in future[s]:
                    figures['reachable_pairs'] += 1
                    gain = any(t in marked and s not in marked for _, marked in by_q)
                    assert obs[t] <= obs[s]
                    assert gain == (obs[t] < obs[s])
                    if len(set(h)) == n:
                        assert gain == (s not in future[t])
    return figures


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('请勿使用 -O 关闭断言')
    total = Counter()
    for n in (1, 2, 3):
        stats = graph_checks(n)
        print('n =', n, dict(stats))
        total.update(stats)
    print('total', dict(total))
    assert total['machines'] == 12420
    assert total['eventual'] == 6972 and total['uniform'] == 6924
    assert total['eventual_only'] == 48
    assert total['all_pairs'] == 124998 and total['distinct_pairs'] == 83232
    assert total['separated'] == 5808 and total['hidden'] == 4632
