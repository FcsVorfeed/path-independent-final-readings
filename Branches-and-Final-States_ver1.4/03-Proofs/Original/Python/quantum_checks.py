"""独立复算。Python 3.10+，仅用标准库，单独计算。
有限检查不能替代任意角度、维数、操作长度的证明。"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def measurements():
    # 甲乙改测 Z。两者分别在 000、111 上各有 1/2 和 1/8。
    # 两者等先验，判别表用 True 表示看到这个串猜甲。
    pairs = [(F(i in (0, 7), 2), F(1, 8)) for i in range(8)]
    scores = {rule: sum(row[not a] for row, a in zip(pairs, rule)) / 2
              for rule in product((False, True), repeat=8)}
    best = max(scores, key=scores.get)
    assert scores[best] == F(7, 8)
    assert best == tuple(i in (0, 7) for i in range(8))
    print('Z 读数判别：256 张表最大成功率', scores[best], '；乙出现非全同的概率', 6 * pairs[1][1])

    # 每方预填 X,Y 的 ± 答案，四个等概率题的目标积为 +,-,-,-。
    wins = Counter()
    for x, y, u, v, w, z in product((1, -1), repeat=6):
        wins[sum(t > 0 for t in (x*u*w, -x*v*z, -y*u*z, -y*v*w))] += 1
    assert wins == {1:32, 3:32}
    print('GHZ 预填表：答对题数与表数', dict(wins))


def absorbing_graphs():
    # 维数 d，0 为吸收点，直接从每个非目标起点向前扩展。
    # 走 d−1 步仍不碰 0 时必有可重复的非目标闭路。
    counts = Counter()
    for dim in range(1, 5):
        maps = [(0,) + tail for tail in product(range(dim), repeat=dim-1)]
        for a, b in product(maps, repeat=2):
            active = set(range(1, dim))
            for _ in range(dim-1):
                active = {f[i] for i in active for f in (a, b)} - {0}
            counts['可避开' if active else '收敛'] += 1
    assert counts == {'可避开':4031, '收敛':151}
    print('吸收图：', sum(counts.values()), dict(counts))


def damping():
    # 两步后对初始非负实数 x,y 的系数可由两个基向量求出。
    # 每一个动作都是线性的，故每个动作字的界也可逐系数检查。
    def step(a, b, flag):
        return (b, 4*a+b) if flag else (2*b, 4*a)  # 每步把分母乘四
    total = 0
    for n in range(13):
        for word in product((0, 1), repeat=n):
            for base in ((1, 0), (0, 1)):
                a, b = base
                for f in word:
                    a, b = step(a, b, f)
                assert 2**n <= a+b <= 4**n // 2**(n//2)
                if base == (1, 0) and not any(word):
                    assert a+b == 4**n // 2**(n//2)
            total += 1
    print('A/B 递推：0 至 12 步共', total, '个动作字逐系数通过，始终用 A 的 a 初态取等。')
    for n in (20, 40):
        frac = F(1, 2**(n//2))
        print(n, '步，精确上界', frac, '即', str(float(100*frac))+'%')
    assert F(1,1024) == F('0.09765625')/100
    assert 1-F(1,1024) == F('99.90234375')/100
    assert F('0.0000954')/100 > F(1,2**20)
    assert F('99.9999046')/100 < 1-F(1,2**20)
    # 删除有限动作集条件后的失败系数例，乘积下界由并集界证明。
    remaining = prod(1 - F(1, 2**(i+1)) for i in range(1, 51))
    assert remaining > F(1, 2)
    print('无穷动作族示例：前 50 步剩余比例', float(remaining))


def cycles():
    # 直接按恰有 j 次相位翻转求和，不预设简式。
    for p in (F(0), F(1,10), F(1,4), F(1,2), F(9,10), F(1)):
        c = {}
        for n in (4, 6):
            c[n] = sum((-1)**j*comb(n,j)*p**j*(1-p)**(n-j) for j in range(n+1))
            assert c[n] == (1-2*p)**n
        assert c[6]**2 == c[4]**3
        if p == F(1,10):
            score = F(1,2)+abs(c[4])/4
            assert score == F('0.6024')
            print('独立 Z 翻相 p=1/10：C4、C6、四边圈判别成功率', c[4], c[6], score)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('请关闭 -O 以执行断言。')
    measurements()
    absorbing_graphs()
    damping()
    cycles()
