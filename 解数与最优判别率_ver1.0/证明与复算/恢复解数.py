"""实验者每次只收到 None（无圈）或不可拆分的解标签。只需标准库。
recover 只访问抽样接口，不访问公式、选边图或解数。B 为已知分母。
标签模式要求同一解总是发出同一个可哈希的标签。可以另选仅有圈模式。"""
from random import Random
from itertools import product
from fractions import Fraction
from collections import Counter
from 接线 import share,rank
if not __debug__:raise RuntimeError('不要关闭断言')

def schedule(B,X,allow_names=True):
    """把 B ln(6(X+1)) 的批量换成保守整数上界 B ceil(log2(6(X+1)))。"""
    assert 0<=X<=48*B
    count=B*(1+min(X,48*B-X))
    names=B*(6*(X+1)-1).bit_length()
    return ('标签',names) if allow_names and names<count else ('频率',count)

def recover(B,sample,allow_names=True):
    """返回 (整数估计, 总份数, 第二阶段所用方法)。非空概率 s/B。
    allow_names=False 时，命中回报可为任意非 None 标记；未命中必须为 None。
    结论是每个允许的解集至少 2/3 正确，无需保证每次都成功。"""
    assert type(B) is int and B>=1
    x=sum(sample() is not None for _ in range(48*B))
    rule,k=schedule(B,x,allow_names)
    if rule=='标签':
        seen=set()
        for _ in range(k):
            tag=sample()
            if tag is not None:seen.add(tag)
        result=len(seen)
    else:
        hits=sum(sample() is not None for _ in range(k))
        result=(2*B*hits+k)//(2*k)
    return result,48*B+k,rule

def instrument(n,expr,seed):
    """只模拟公开的 ZZ 输出分布。实际调用时可以替换成真实的独立记录源。"""
    g=share(n,expr)
    ix=[g.ctr.index(i) for i in range(n)]
    rng=Random(seed)
    def read():
        M=g.sample(tuple(rng.getrandbits(1) for _ in range(n+1)))
        if rank(g.edges(M))==0:return None
        return tuple(M[j] for j in ix)
    return read

def check():
    for B in (1,2,4,8,16,32):
        for x in range(48*B+1):
            tag,k=schedule(B,x)
            assert k>=B
            if tag=='标签':
                assert 2**(k//B)>=6*(x+1)
            else:
                assert k==B*(1+min(x,48*B-x))
        for s in range(B+1):
            v=min(s,B-s)
            assert v==0 or Fraction(s*(B-s),B*(1+24*v))<Fraction(1,24)
    # 标签及其数量不假设可由公式直接计算。下面从实际生成的选边图逐个核对。
    for n in (1,2,3,4,5):
        for s in range(1+(1<<n)):
            # 构造值小于 s 的布尔公式，变量 i 对应第 i 个低位。
            expr=('&',1,('!',1))
            for i in range(n):
                expr=('|' if s>>i & 1 else '&',('!',i+1),expr)
            if s==1<<n:expr=('|',1,('!',1))
            g=share(n,expr)
            tags=Counter()
            for z in product((0,1),repeat=n+1):
                M=g.sample(z)
                if rank(g.edges(M)):
                    tags[sum(M[g.ctr.index(i)]<<i for i in range(n))]+=1
            assert tags==Counter({j:2 for j in range(s)})
    print('标签区间 1–5 位的全部前缀大小均通过。每个解有两种闭边编号。')
    for name,expr in [('x 或 y',('|',1,2)),('x 与 非x',('&',1,('!',1))),('x 或 非x',('|',1,('!',1)))]:
        for labeled in (True,False):
            print('演示',name,'可用标签',labeled,'估计、份数及使用方法',recover(4,instrument(2,expr,4571),labeled))
    for B in [32,256,4096]:
        # 仅展示代入 E[X] 时选择哪种方法，不把该代入值当成期望停止时间。
        print('B',B,'试测均值处选择',[(s,schedule(B,48*s)) for s in (0,1,B//2,B-1,B)])
    print('OK')
if __name__=='__main__':check()
