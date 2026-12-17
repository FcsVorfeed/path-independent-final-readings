"""从点线直接生成最近优先表图，验证简单图的交叠、粗路径计数、逐块等距构造和反例。
所有等距内积按同一时刻的出发点使用根式的成对消去来检查，同时直接构造浮点列。
"""
from collections import defaultdict,Counter
from itertools import combinations,product
from math import sqrt
from network import Network,serial,bits
import numpy as np

def coarse(g,deep=True):
    levels,T,mu=g.expand()
    by,real=g.path_groups()
    assert {s:n for s,(n,q) in T.items()}==dict(real)
    assert set(T)==g.all_stops()
    frontier={0:{()}}
    cpmax=1; multi=0; ncols=0; clashes=0; simple=True
    for k,(a,b) in g.ends.items():
        if any(g.ends[i]==(a,b) and i<k for i in g.down[a]):simple=False
    for j,edges in enumerate(levels):
        assert set(edges)==set(frontier)
        nex=defaultdict(set);slots=defaultdict(dict)
        parents=defaultdict(lambda:defaultdict(set))
        accum=defaultdict(list)
        for s,paths in frontier.items():
            src=g.ends[g.choices(s)[0]][0];opts=g.down[src]
            assert set(edges[s])=={s^(1<<i) for i in opts}
            weight={e:(11*e+2+7*j+src)%9+1 for e in opts}
            den=sum(weight.values())
            for e in opts:
                t=s^(1<<e)
                dst=g.ends[e]
                ext={a+(dst,) for a in paths}
                parents[t][dst]|=ext
                nex[t]|=ext
            if deep:
                for hist in sorted(paths):
                    ncols+=1;norm=0
                    for e in opts:
                        dst=g.ends[e]
                        out=(s^(1<<e),hist+(dst,))
                        sign=(-1)**sum(s>>f&1 for f in opts if f<e and g.ends[f]==dst)
                        amp=sign*sqrt(weight[e]/den);norm+=amp*amp
                        for old,sign0,w,d,val in slots[out].values():
                            accum[old,ncols].append((sign*sign0,weight[e]*w,den*d,val*amp))
                        slots[out][ncols]=(ncols,sign,weight[e],den,amp)
                    assert abs(norm-1)<1e-12
        for t,groups in parents.items():
            assert sum(len(group) for group in groups.values())==len(nex[t])
            for dest,group in groups.items():
                opts=[k for k in g.down[dest[0]] if g.ends[k]==dest]
                chosen=next((e for e in opts if t>>e&1),opts[0])
                prev=t^(1<<chosen)
                assert prev in frontier and t in edges[prev]
                assert {path+(dest,) for path in frontier[prev]}==group
            if len(groups)>1:multi+=1
        for vs in accum.values():
            # 两个不同输入共同贡献同一输出时，必须另有恰好一次相反贡献。
            assert len(vs)==2 and vs[0][0]==-vs[1][0] and vs[0][1:3]==vs[1][1:3]
            assert abs(vs[0][-1]+vs[1][-1])<2e-14
            clashes+=1
        if simple:
            assert not accum
            for s,t in combinations(edges,2):
                assert len(edges[s].keys()&edges[t].keys())<=1
        frontier=nex
        cpmax=max(cpmax,max(len(vs) for vs in nex.values()))
    assert dict(frontier)==dict(by)
    assert cpmax==max(map(len,by.values()))
    assert mu==max(real.values()) and mu>=cpmax
    if simple:assert mu==cpmax
    origins=[set() for i in range(g.n)]
    for v in g.order: origins[v].add(v)
    singleton=True
    for v in sorted(range(g.n),key=g.height.__getitem__,reverse=True):
        if len(set(g.ends[i] for i in g.down[v]))>=2 and len(origins[v])>1:
            singleton=False
        for e in g.down[v]:
            w=g.ends[e][1]
            if w>=0:origins[w]|=origins[v]
    assert singleton==(cpmax==1)
    return (int(simple),mu,cpmax,ncols,multi,clashes)

def small():
    stats=Counter()
    for n in range(1,6):
        candidates=list(combinations(range(n),2))
        for flag in range(1<<len(candidates)):
            if flag.bit_count()<n-1:continue
            wire=[candidates[k] for k in bits(flag)]
            try:g=Network(n,wire,0)
            except ValueError:continue
            for init in range(1<<n):
                simple,mu,cm,ncols,multi,cl=coarse(Network(n,wire,init))
                assert simple==1 and cl==0
                stats['图与初灯组合']+=1
                stats['须额外记忆']+=int(mu>1)
                stats['列']+=ncols
                stats['不同点合流']+=multi
                stats['最大维数']=max(mu,stats['最大维数'])
    print('枚举 1–5 点简单连通标号图、固定 0 出口、全部初灯。',dict(stats))
    # 两边中间确实分叉，且可有同束，三种起始灯使用程度。
    stats=Counter()
    skeleton=[(0,1),(0,2),(1,3),(2,3),(3,4)]
    for sizes in product(range(1,4),range(1,3),range(1,3),range(1,3),range(1,3)):
        wire=[e for e,reps in zip(skeleton,sizes) for _ in range(reps)]
        for init in range(1<<5):
            if (init>>1).bit_count()>3:continue
            ss,mu,cm,ncols,multi,cl=coarse(Network(5,wire,init))
            stats['图与初灯组合']+=1; stats['列']+=ncols
            stats['严格节约']+=int(mu>cm)
            stats['不同线束合流']+=multi
            stats['成对相消']+=cl
            stats['最大节约倍数']=max(mu/cm,stats['最大节约倍数'])
    assert stats['成对相消']>0 and stats['严格节约']>0
    print('五点并行束。概率非均匀且依赖出发点和时刻。',dict(stats))

def negative():
    # 两平行线访问两遍，根上再接一根确定线。只保留同束路径标签足够。
    g=Network(3,[(0,1),(0,1),(1,2)],6)
    assert coarse(g)[1:3]==(2,1)
    X=np.array([[0,1],[1,0]],float);Z=np.diag([1,-1])
    U=(np.kron(X,np.eye(2))+np.kron(Z,X))/sqrt(2)
    assert np.allclose(U.T@U,np.eye(4)) and np.allclose(U@U,np.eye(4))
    assert np.allclose((abs(U)**2@abs(U)**2)[:,0],[.5,0,0,.5])
    print('两平行线不监测的末概率',(abs((U@U)[:,0])**2).round(6))
    print('两次都监测的末概率',(abs(U)**2@abs(U)**2)[:,0])
    # 同表概率随上次翻哪根线而异，内积两项不等长。
    products=np.sqrt(np.array([.75,.25])**2)
    assert products[0]-products[1]==.5
    # 一个真实的五点反例。第一次分岔只允许左支，终局集合与概率保持，维数改变。
    net,bl,_=serial((2,),1,1)
    all_seqs=list(net.enumerate())
    keep=[(s,k,2*p) for s,k,p in all_seqs if k[0]==bl[0][0][0]]
    def totals(records):
        out=Counter()
        for s,k,p in records:out[s]+=p
        return out,max(Counter(s for s,k,p in records).values())
    a,b=totals(all_seqs),totals(keep)
    assert net.n==5 and a[0]==b[0] and a[1]==2 and b[1]==1
    print('删掉第一遍的一种选择，终局和概率相同，最大前史数',a[1],b[1])

if __name__=='__main__':
    negative()
    small()
    print('OK')
