"""检验“选到出口点”和“出口点亮时抢先处理”产生的差异。无外部依赖。"""
from functools import lru_cache


def run(priority):
    neg_inputs = ("S", "R")
    inner = ("SL", "SR", "LD", "RD")
    wires = inner + ("D!",)
    by_node = {v: [e for e in wires if v in e] for v in "SLRD"}
    # 所有下行线按高点、低点顺序记名。D! 表示出口线。
    @lru_cache(None)
    def explore(minus):
        lights = [v for v, incident in by_node.items()
                  if ((v in neg_inputs) + sum(e in minus for e in incident)) % 2]
        if not lights:
            return {(tuple(e for e in wires if e in minus), ())}
        if priority and "D" in lights:
            lights = ["D"]
        histories = set()
        for e in wires:
            if e[0] in lights:
                for table, suffix in explore(minus ^ {e}):
                    histories.add((table, (e,) + suffix))
        return histories

    paths = explore(frozenset())
    lengths = {end: sorted({len(path) for table, path in paths if table == end})
               for end in sorted({table for table, _ in paths})}
    return lengths, paths


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请关闭 -O 以保留断言。")
    a, b = ("SR",), ("SL", "LD", "RD")
    normal, all_paths = run(False)
    priority, forced_paths = run(True)
    print("选到 D 才必须翻出口", normal)
    print("D 一亮就立即抢先翻出口", priority)
    assert normal == {a: [1, 3, 5], b: [3, 5]}
    assert priority == {a: [1, 5], b: [5]}
    witness = (a, ("RD", "SR", "RD"))
    assert witness in all_paths and witness not in forced_paths
    assert forced_paths < all_paths
    print("三步中第一步 RD 后 D 已亮。若出口抢先，第二步 SR 就不能执行。")
    print("两种规则的全部停机历史数分别为", len(all_paths), len(forced_paths))
