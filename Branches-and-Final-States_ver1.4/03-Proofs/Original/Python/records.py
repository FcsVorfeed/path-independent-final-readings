"""直接比对可见读数的未来、穷举布尔判据、正向封闭集和逆向标记。
枚举一至三状态的一切有向关系（含自环、死端），观察值域为 0,1,2。
不需要任何第三方库。"""
from itertools import product
from collections import Counter


def closures(rows):
    result = []
    for s in range(len(rows)):
        seen, stack = {s}, [s]
        while stack:
            for v in rows[stack.pop()]:
                if v not in seen:
                    stack.append(v)
                    seen.add(v)
        result.append(seen)
    return result


def subsets(n):
    for mask in range(1 << n):
        yield {u for u in range(n) if mask & (1 << u)}


def verify(n):
    pts = range(n)
    stats = Counter()
    colors = tuple(product((0, 1, 2), repeat=n))
    questions = tuple(product((False, True), repeat=3))
    for rows in product(subsets(n), repeat=n):
        stats["graphs"] += 1
        cones = closures(rows)
        closed = [b for b in subsets(n) if all(rows[x] <= b for x in b)]
        for yes in subsets(n):
            # 用一步前驱反复标记所有可能推翻当前答案的状态。
            for zone in (yes, set(pts) - yes):
                bad = set(pts) - zone
                while True:
                    old = bad.copy()
                    bad.update(s for s in pts if rows[s] & old)
                    if bad == old:
                        break
                good = {s for s in pts if cones[s] <= zone}
                certificate = set().union(*(b for b in closed if b <= zone))
                assert set(pts) - bad == certificate == good
                stats["certificates"] += n
        for h in colors:
            obs = [{h[v] for v in cone} for cone in cones]
            # 直接遍历所有问题和可能的封闭证书，不以交集条件生成判据。
            separated = set()
            for q in questions:
                label = [q[o] for o in h]
                safe = set().union(*(b for b in closed if len({label[v] for v in b}) == 1))
                separated.update((s,t) for s in safe for t in safe if label[s] != label[t])
            for s,t in product(pts, repeat=2):
                direct = (s,t) in separated
                assert direct == obs[s].isdisjoint(obs[t])
                if len(set(h)) == n:
                    assert direct == cones[s].isdisjoint(cones[t])
                if direct:
                    assert cones[s].isdisjoint(cones[t])
                elif cones[s].isdisjoint(cones[t]):
                    stats["hidden_by_observation"] += 1
                stats["observer_pairs"] += 1
                stats["distinguishable"] += int(direct)
    return stats


if __name__ == "__main__":
    total = Counter()
    for n in (1,2,3):
        row = verify(n)
        print(n, dict(row))
        total.update(row)
    print("TOTAL RECORDS", dict(total))
