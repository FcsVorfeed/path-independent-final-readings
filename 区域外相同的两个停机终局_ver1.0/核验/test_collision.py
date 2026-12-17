"""验证 collision.py 。直接对灯、线、出口逐步搜索，含任意调度和相消。"""
from collision import Network,mask,basis,bits,kernel
from itertools import combinations,product
from collections import Counter
from random import Random
if not __debug__:raise RuntimeError("不要关闭断言")

def sub(x):
    y=x
    while True:
        yield y
        if y==0:break
        y=(y-1)&x

def direct(n,E,lights,D):
    # 另算距离与动作表，不调用求解器中的下降锥、基、流、重放。
    d={D:1}
    for k in range(1,n):
        for u,v in E:
            if d.get(u)==k:d.setdefault(v,k+1)
            if d.get(v)==k:d.setdefault(u,k+1)
    assert len(d)==n
    moves=[[(1<<len(E),1<<D)] if i==D else [] for i in range(n)]
    for j,(u,v) in enumerate(E):
        if d[u]<d[v]:u,v=v,u
        if d[u]>d[v]:moves[u].append((1<<j,(1<<u)|(1<<v)))
    seen=set();stack=[(0,mask(lights))];T=set();A=0
    while stack:
        x,b=stack.pop()
        if (x,b) in seen:continue
        seen.add((x,b));A|=x
        if b==0:T.add(x)
        for u in bits(b):
            for e,y in moves[u]:stack.append((x^e,b^y))
    assert {x>>len(E) for x in T}=={len(lights)%2}
    return T,A&((1<<len(E))-1)

def verify(n,E,lights,D,count,exhaust):
    g=Network(n,E,lights,D)
    T,A=direct(n,E,lights,D)
    assert A==g.A
    diff={x^y for x in T for y in T}
    count['初态']+=1
    count['终局合计']+=len(T)
    # 独立求 q 对终局差的最小个数，不预先假定可达差形成空间。
    levels={0:0}
    level={0}
    while level:
        more={}
        for x in level:
            for y in diff:
                if x^y not in levels:more[x^y]=levels[x]+1
        levels.update(more);level=set(more)
    count['最大对数']=max(count['最大对数'],max(levels.values()))
    assert len(levels)==1<<len(basis(E,A))
    for x,q in levels.items():
        assert g.pair_count(x)==q,(n,E,lights,D,x,q)
        count['掩码']+=1
        if q>1:
            f,err=g.flow(x,q-1)
            assert f is None and err['reason']=='cut'
            count['多对掩码']+=1
    cols,delta=g.safe_space()
    W={0}
    for x in cols:W|={x^z for z in W}
    assert len(W)==2**len(cols) and W<=diff and len(levels)==len(W)*(2**delta)
    # 暴力枚举灯子集，与匹配余维的极小极大公式对照。
    Z=[i for i in lights if not g.cover(i)]
    best=0
    for pick in sub(mask(Z)):
        other=0
        for v in lights:
            if not (pick>>v&1):other|=g.cone[v]
        best=max(best,len(basis(E,A))-len(basis(E,other))-2*pick.bit_count())
    assert best==delta
    if delta:count['正余维']+=1
    if all(g.paths[i]<=4 for i in lights):assert delta<=len(Z)
    cover=all(g.cover(v) for v in lights)
    if cover:assert set(levels)==diff
    if len(lights)==1 and lights[0]!=D:
        w=next(k for k in range(1,A.bit_count()+1) if g.cover(lights[0],k))
        assert max(levels.values())==w//2
        count['单灯宽度']+=1
    # 不可走的线恒定。大图只提交一批子区域。
    areas=sub(A) if exhaust else [A,0]+[A&rng.getrandbits(len(E)) for _ in range(8)]
    for S in areas:
        expected=any(x and not x&~S for x in diff)
        r=g.solve(S)
        count['区域']+=1
        count['算法 '+r['method']]+=1
        assert expected==r['exists'],(n,E,lights,D,S,r)
        rank=len(basis(E,S))
        if rank>delta:
            assert expected and kernel(cols,S) in diff and kernel(cols,S)!=None
            count['维数保证']+=1
        if g.outside_load(S)<=1:
            assert bool(rank)==expected==bool(g.outside_witness(S))
            count['区外至多一线']+=1
        if expected:
            x,y=r['runs']
            a,b=(mask(z['flipped'])|(z['output_flip']<<len(E)) for z in (x,y))
            assert a in T and b in T and a!=b and (a^b)==mask(r['difference']) and not (a^b)&~S
            count['肯定']+=1
        if expected or not exhaust:
            res=g.solve(S,shortest=True)
            assert res['exists']==expected
            if expected:
                assert len(res['difference'])==min(x.bit_count() for x in diff if x and not x&~S)
                count['最短']+=1

def all_tiny():
    counts=Counter()
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for subset in range(1<<len(pairs)):
            E=[pairs[j] for j in bits(subset)]
            try:Network(n,E,[])
            except ValueError:continue
            counts['图']+=1
            for light in range(1<<n):
                verify(n,E,list(bits(light)),0,counts,True)
    print('简单图，固定 D=0，1–5 点',dict(counts),flush=True)
    counts=Counter()
    for n in range(2,5):
        pairs=list(combinations(range(n),2))
        for mult in product((0,1,2),repeat=len(pairs)):
            if 2 not in mult:continue
            E=[p for p,m in zip(pairs,mult) for _ in range(m)]
            try:Network(n,E,[])
            except ValueError:continue
            counts['图']+=1
            for light in range(1<<n):
                verify(n,E,list(bits(light)),0,counts,True)
    print('含平行线，每对至多两根，2–4 点',dict(counts),flush=True)

def larger():
    counts=Counter()
    for n in range(6,10):
        for _ in range(180):
            E=[(j,rng.randrange(j)) for j in range(1,n)]
            extra=[(j,i) for j in range(n) for i in range(j) if (j,i) not in E]
            E+=rng.sample(extra,rng.randrange(1,min(6,len(extra))+1))
            verify(n,E,list(bits(rng.randrange(1,1<<n))),rng.randrange(n),counts,False)
    print('有编号简单图，6–9 点随机，种子 65133',dict(counts),flush=True)

def boundaries():
    E=[(1,0),(2,0),(3,1),(3,2),(4,1),(4,2),(5,3),(5,4)]
    for lamps in ([5],[3,5],[3,4,5]):
        g=Network(6,E,lamps)
        print('六点',lamps,'指定差需要的对数',g.pair_count(60),'判定',g.solve(60))
        assert g.solve(60)['exists']==(len(lamps)>1)
    # 每条路至多一根区外线，存在某个碰撞，但不保证某个预先指定的圈。
    g=Network(6,E,[5])
    assert g.outside_load(255)==0 and g.solve(255)['exists'] and g.flow(60)[0] is None
    assert not g.solve(52)['exists'] and g.flow(4)[1]['reason']=='odd degree'
    # 四条平行路径，任一二边圈能实现，但四线同时翻转需要两对。
    g=Network(2,[(1,0)]*4,[1])
    assert g.pair_count(15)==2 and all(g.pair_count(mask(p))==1 for p in combinations(range(4),2))
    # 交叉支路和零列，区外消元必须排除落在全零向量的依赖。
    assert kernel([3,3],4) is None and kernel([3,7],4)==4
    # 极多路线，不做路径枚举。每个菱形共四根内线。
    E=[];head=0
    for _ in range(50):
        a,b,c=head+1,head+2,head+3
        E.extend([(a,head),(b,head),(c,a),(c,b)]);head=c
    g=Network(head+1,E,[head])
    assert g.cover(head,2) and not g.cover(head,1) and g.pair_count(g.A)==1
    print('50 个串联菱形，路线数 2^50，覆盖仅需两路，200 位全差只需一对')
    # 多个六点模块共用 D，存在活动圈也无法得到非零差。
    for k in (1,2,3):
        E=[];lights=[];region=0
        for i in range(k):
            a,b,c,d,x=range(5*i+1,5*i+6)
            E.extend([(a,0),(b,0),(c,a),(c,b),(d,a),(d,b),(x,c),(x,d)])
            region|=60<<(8*i);lights.append(x)
        g=Network(5*k+1,E,lights)
        assert not g.solve(region)['exists']
        assert g.safe_space()[1]==len(basis(E,region))==k
    print('边界例通过')
if __name__=='__main__':
    rng=Random(65133)
    boundaries()
    all_tiny()
    larger()
    print('OK')
