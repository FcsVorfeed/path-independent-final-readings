"""强制制造重合的下降子图，用独立的逐步模拟检查线性子空间和预测下界。"""
from random import Random
from collections import Counter
from test_collision import direct
from collision import Network,mask,bits,kernel,basis
if not __debug__:raise RuntimeError('请勿关闭断言')
rng=Random(54138)
stats=Counter()
for _ in range(520):
    a=rng.randint(2,4); b=rng.randint(2,5); h=rng.randint(1,3)
    n=1+a+b+h
    E=[(v,0) for v in range(1,a+1)]
    for u in range(1+a,1+a+b):
        E.extend((u,v) for v in rng.sample(range(1,1+a),rng.randint(1,min(a,3))))
    lights=list(range(1+a+b,n))
    for u in lights:
        E.extend((u,v) for v in rng.sample(range(1+a,1+a+b),rng.randint(2,min(3,b))))
    rng.shuffle(E)
    g=Network(n,E,lights)
    if len(basis(E,g.A))>8:continue
    cols,delta=g.safe_space()
    W={0}
    for z in cols:W|={w^z for w in W}
    T,A=direct(n,E,lights,0)
    diff={x^y for x in T for y in T}
    assert W<=diff and len(W)==2**len(cols)
    assert (len(cols)+delta)==len(basis(E,A))
    # 匹配公式用所有例外灯的子集暴力核对。
    bad=mask(v for v in lights if not g.cover(v))
    gap=0
    for i in range(1<<h):
        x=mask(v for j,v in enumerate(lights) if i>>j&1)
        if x&~bad:continue
        other=0
        for v in lights:
            if not (x>>v&1):other|=g.cone[v]
        gap=max(gap,len(basis(E,A))-len(basis(E,other))-2*x.bit_count())
    assert gap==delta
    stats['实例']+=1;stats['子空间元素']+=len(W)
    stats['余维大于零']+=delta>0
    stats['余维小于例外灯数']+=delta<bad.bit_count()
    row=mask(j for j in bits(A) if g.h[g.arcs[j][0]]==3)
    for S in [row,A]+[rng.getrandbits(len(E))&A for _ in range(10)]:
        k=len(basis(E,S))
        r=g.solve(S)
        stats['区域']+=1;stats['算法 '+r['method']]+=1
        count=sum(x!=0 and not x&~S for x in diff)
        assert r['exists']==bool(count)
        assert count>=2**max(0,k-delta)-1
        if r['exists']:assert mask(r['difference']) in diff
print('四层，种子 54138，活动圈维数不超过 8',dict(stats))
# 调整内部两根线的编号，使生成森林的两个基本圈都无法独自出现。
from paired import theta
d=theta(True)
d['edges'][0],d['edges'][1]=d['edges'][1],d['edges'][0]
g=Network(d['n'],d['edges'],d['lights'])
S=mask(d['region'])
assert all(g.flow(c)[0] is None for c in basis(g.edges,S))
ans=g.solve(S)
assert ans['method']=='safe-space' and mask(ans['difference'])==255
print('基本圈逐个失败但替换后找到见证',ans)
# 14 个只亮顶灯的六点模块，2^14 个偶度掩码经无弦圈清单缩为 14 个候选。
e=[];region=0;on=[]
for i in range(14):
    a,b,c,d,x=range(5*i+1,5*i+6)
    e.extend([(a,0),(b,0),(c,a),(c,b),(d,a),(d,b),(x,c),(x,d)])
    region|=60<<(8*i);on.append(x)
g=Network(71,e,on)
ans=g.solve(region)
assert ans['method']=='chordless' and len(g.chordless_list(region))==14 and not ans['exists']
print('14 个互不相交的方块',ans)
print('OK')
