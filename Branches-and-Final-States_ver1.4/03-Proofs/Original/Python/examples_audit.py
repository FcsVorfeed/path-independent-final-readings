"""独立记录文中几个可手算例子的完整状态与判据。Python 标准库。"""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import prod

def walk(nodes, wire, exits, negative, lamps, order=None):
    """用正负号重算每个乘积，枚举每次翻线。wire 按下降方向列出。"""
    depth = {exits:1}
    rest = set(nodes)-{exits}
    while rest:
        prev = len(rest)
        for v in tuple(rest):
            if any(b in depth for a,b in wire if a==v):
                depth[v]=1+min(depth[b] for a,b in wire if a==v and b in depth)
                rest.remove(v)
        assert len(rest)<prev
    assert all(depth[a] == depth[b]+1 for a,b in wire)
    links = tuple(wire)+((exits,'_'),)
    start = tuple(-1 if a+b in negative else 1 for a,b in links)
    active = lambda state: [v for v in nodes if prod(state[i] for i,e in enumerate(links) if v in e) * (-1 if v in lamps else 1)<0]
    ends=defaultdict(list)
    def step(state,hist):
        on=active(state)
        if not on:
            ends[state].append(hist)
            return
        if order=='near':
            on=[min(on,key=lambda v:(depth[v],v))]
        elif order=='port' and exits in on:
            on=[exits]
        elif order=='far':
            h=max(depth[v] for v in on)
            on=[v for v in on if depth[v]==h]
        elif isinstance(order,tuple):
            if len(hist)>=len(order) or order[len(hist)] not in on: return
            on=[order[len(hist)]]
        for i,(a,b) in enumerate(links):
            if a not in on: continue
            nxt=state[:i]+(-state[i],)+state[i+1:]
            assert sum(depth[v] for v in active(nxt)) < sum(depth[v] for v in active(state))
            step(nxt,hist+(a+b,))
    step(start,())
    return active(start),ends

def check_roots():
    """单位圆每半圈取样。额外记录一次经过 0 时比值不再有定义的例子。
    有限取样验证表中数值，沿任意避零路径的结论用连续性证明。
    """
    for direction in (-1,1):
        for initial in (-1,1):
            for sign in (-1,1):
                u=complex(initial)
                v=sign*u
                for k in range(5):
                    # 每一段沿 w=exp(iθ) 的半圈，连续根按 exp(iθ/2) 转过四分之一圈。
                    w=(-1)**k
                    assert u*u==w==v*v and v/u==sign
                    if k%2==0:
                        assert (u,v)==(initial*(-1)**(k//2),sign*initial*(-1)**(k//2))
                    u*=direction*1j
                    v*=direction*1j
    # t 从负到正，w=t²、u=t、v=|t| 连续，t=0 处两个根重合。
    pairs=[(t,abs(t)) for t in (-1,0,1)]
    assert all(u*u==v*v for u,v in pairs)
    assert pairs[1]==(0,0) and [v/u for u,v in pairs if u]==[-1,1]
    print('两根沿单位圆正反方向各绕两圈，四组初值、每组每向五个采样点，均满足平方与比值关系。经过 0 时可由 −1 变到 +1。')

def check_diamond():
    args=('SLRD',('SL','SR','LD','RD'),'D')
    on,original=walk(*args,{'D_'},'SD')
    print('单灯例，起初亮',on,'终局与步数', {e:sorted({len(h) for h in hs}) for e,hs in original.items()})
    assert on==['S'] and all(len(h)==3 for hs in original.values() for h in hs)
    on,new=walk(*args,set(),'SR')
    near=walk(*args,set(),'SR','near')[1]
    a=(1,-1,1,1,1)
    b=(-1,1,-1,-1,1)
    lengths=lambda rows:{e:sorted({len(h) for h in hs}) for e,hs in rows.items()}
    assert on==['S','R'] and lengths(new)=={a:[1,3,5],b:[3,5]}
    assert lengths(near)=={a:[5],b:[5]}
    for e,hs in near.items():
        print('两灯例最近优先',e,hs)
    assert set(walk(*args,set(),'SR',tuple('RDSRD'))[1])=={a}
    assert set(walk(*args,set(),'SR',tuple('RDSLD'))[1])=={b}
    print('两灯例自由选择',lengths(new))
    port=walk(*args,set(),'SR','port')[1]
    assert lengths(port)=={a:[1,5],b:[5]}
    print('若额外强制出口点一亮就抢先处理，第一张表少了 3 步，第二张也失去 3 步',lengths(port))
    assert all(h.count('D_')==2 for hs in new.values() for h in hs if len(h)==5)

def check_farthest():
    args=('0123456',('65','53','54','31','42','10','20'),'0',set(),'3456')
    free=walk(*args)[1]
    near=walk(*args,'near')[1]
    far=walk(*args,'far')[1]
    assert set(near)==set(free) and len(free)==2 and len(far)==1
    assert {len(h) for hs in far.values() for h in hs}=={5}
    assert {len(h) for hs in near.values() for h in hs}=={15}
    short=next(e for e,hs in free.items() if ('53','65','54') in hs)
    assert short not in far
    print('七点图 65 53 54 31 42 10 20，亮 3456。自由调度可在 3 步完成，最远优先只有 5 步且缺一终局，最近优先两终局都有且均为 15 步。')

def cycle_dim(nodes,edges):
    groups=[{a} for a in nodes]
    for a,b in edges:
        ga=next(s for s in groups if a in s)
        gb=next(s for s in groups if b in s)
        if ga!=gb:
            ga.update(gb)
            groups.remove(gb)
    return len(edges)-len(nodes)+len(groups)

def check_field():
    nodes='uvabD'
    edges=['ua','ub','va','vb','aD','bD']
    visible=['ua','va','aD']
    _,terminals=walk(nodes,edges,'D',set(),'uv')
    projected={tuple(int(s[edges.index(x)]<0) for x in visible) for s in terminals}
    assert projected=={(0,0,0),(0,1,1),(1,0,1),(1,1,0)}
    zero,p,q,r=sorted(projected)
    assert all((a^b)==c for a,b,c in zip(p,q,r)) and p!=q and p!=zero and q!=zero
    det=p[0]*(q[1]*r[2]-q[2]*r[1])-p[1]*(q[0]*r[2]-q[2]*r[0])+p[2]*(q[0]*r[1]-q[1]*r[0])
    full=cycle_dim(nodes,edges)
    rest=cycle_dim(nodes,[e for e in edges if e not in visible])
    assert (full,rest,det)==(2,0,2)
    print('五点图，观察 ua va aD',sorted(projected),'非零行行列式',det)
    print('圈数',full,'删除观察边后',rest,'仿射维数在 F₂ 为 2，在实数域为 3。')

def check_quantum():
    # X 基投影，目标为 GHZ+。甲以 |G⟩⟨G| 留下，乙为 X 基乘积态的混合。
    # 这里把计算基下的 A、B 当作有理矩阵重新计算。± 基的振幅分母为 √8。
    words=list(product((1,-1),repeat=3))
    def amp(s,i):
        return prod(s[k] for k in range(3) if (i>>k)&1)
    def a(i,j): return F(int(i in (0,7) and j in (0,7)),2)
    def b(i,j):
        return sum(F((1+prod(s))**2*amp(s,i)*amp(s,j),128) for s in words)
    # B=Π+/4=(I+XXX)/8。ρ_A 是其中一个方向，Bρ_A=ρ_A/4。
    assert all(b(i,j)==F(int(i==j or i+j==7),8) and
               sum(b(i,k)*a(k,j) for k in range(8))==a(i,j)/4 for i,j in product(range(8),repeat=2))
    assert sum(max(a(i,i),b(i,i)) for i in range(8))/2==F(7,8)
    print('Z 读到 001，甲、乙各自概率',a(1,1),b(1,1),'。Bρ_A=ρ_A/4，等先验单份判对率 7/8。')
    # 把 64 张预填表按给定权重混合，核对两组统计量对应的全部概率。
    total=0
    for c in (F(-1,2),F(-1,7),F(0),F(1,2)):
        for s in (F(-1,2),F(1,4),F(1,2)):
            table=defaultdict(F)
            for l in product((1,-1),repeat=6):
                def answers(idx):return tuple(l[2*k+int(b)] for k,b in enumerate(f'{idx:03b}'))
                u=[prod(answers(i)) for i in range(8)]
                m0=u[0]-u[3]-u[5]-u[6]
                m1=u[1]+u[2]+u[4]-u[7]
                weight=(1+c*m0)*(1+s*m1)/64
                assert type(weight)==F and weight>=0
                for i in range(8): table[(i,answers(i))]+=weight
            for i,abc in product(range(8),words):
                expect=(1+prod(abc)*(c,s,s,-c,s,-c,-c,-s)[i])/8
                assert table[i,abc]==expect
                total+=1
    print('8 个设置的 8 种输出逐项核对，12 对有理参数共',total,'格。')

def check_noisy_cycles():
    # 3 条长为 2 的并行支路。两基圈共享第一条支路。
    def label(e,c):
        return sum(e[i] for i in c)%2
    p=F(1,10)
    law=defaultdict(F)
    for e in product((0,1),repeat=6):
        a,b=label(e,(0,1,2,3)),label(e,(0,1,4,5))
        law[a,b]+=p**sum(e)*(1-p)**(6-sum(e))
    d=sum(abs(x-F(1,4)) for x in law.values())/2
    assert d==3*abs(1-2*p)**4/4
    assert law[0,0]!=(law[0,0]+law[0,1])*(law[0,0]+law[1,0])
    print('两基圈共边，p=1/10。联合分布',dict(law),'相对均匀分布的总变差',d)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('请保持断言开启')
    check_roots()
    check_diamond()
    check_farthest()
    check_field()
    check_quantum()
    check_noisy_cycles()
