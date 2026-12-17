"""第 11–12 页顶点覆盖构造。Python 标准库。
对小输入枚举中层集合，在实际接线上计算连通上游割。对有覆盖的实例构造真实走法。
"""
from itertools import combinations,product
from collections import Counter,defaultdict
from 割与回路 import run
if not __debug__:raise RuntimeError('请勿禁用断言')

def build(E,K,parallel=False):
    E=[tuple(sorted(e)) for e in E]
    m=len(E)
    assert all(x!=y for x,y in E) and len(set(E))==m and m>=1 and 0<=K<=m
    levels={};lights=set();W=[];visible=0
    ports=defaultdict(list);previous=defaultdict(set)
    def node(u,h,lit=False):
        assert u not in levels
        levels[u]=h
        if lit:lights.add(u)
        return u
    def link(u,v,see=False):
        nonlocal visible
        assert levels[u]==levels[v]+1
        if see:visible|=1<<len(W)
        ports[u].append(len(W));previous[v].add(u)
        W.append((u,v))
        return len(W)-1
    def lamp(u,j):
        s=node(('l',u,j),levels[u]+1,True);link(s,u)
        return s
    h=3 if parallel else 4
    D=node('D',1)
    A=node('A',h)
    sources=[lamp(A,j) for j in range(3*m-K)]
    Z=D if parallel else node('Z',2)
    if not parallel:link(Z,D)
    for i in range(2):
        p=node(('p',i),h-1); link(A,p,True);link(p,Z,True)
    deg=Counter(v for e in E for v in e)
    V={v:node(('v',v),h,True) for v in deg}
    roots={v:[lamp(u,j) for j in range(deg[v])] for v,u in V.items()}
    Q={i:node(('q',i),h,True) for i in range(m)}
    M={}
    for i,e in enumerate(E):
        for v in e:
            b=M[i,v]=node(('M',i,v),h-1)
            for u in A,V[v],Q[i]:link(u,b)
            for j in range(3):
                if parallel:link(b,D)
                else:
                    p=node(('r',i,v,j),2);link(b,p);link(p,D)
    assert parallel or len(set(W))==len(W)
    assert all(ports[u] for u in levels if u!=D)
    assert len(lights)==6*m-K+len(V)
    return dict(E=E,K=K,levels=levels,lights=lights,W=W,visible=visible,ports=ports,
                previous=previous,V=V,roots=roots,Q=Q,M=M,sources=sources,A=A,D=D)

def checkcut(U,g):
    assert U and 'D' not in U and all(g['previous'][v]<=U for v in U)
    return sum(1<<j for j,(a,b) in enumerate(g['W']) if a in U and b not in U)

def max_excess(g):
    # 所有非根且可能提高连通割剩余量的选择，在四层（多重图为三层）的节点中。
    # 在已选父节点允许时加入所有 M，权重保持为 0，可最大化连通性。
    # 其余是独占叶或汇合后通向 D 的链，对上界无增益。
    keys=['A',*g['V'].values(),*g['Q'].values()]
    best=0
    weights={v:len(g['ports'][v])-int(v in g['lights']) for v in g['levels']}
    for a,b in g['W']:weights[b]-=1
    assert weights['A']==2-len(g['E'])+g['K']
    for mask in range(1,1<<len(keys)):
        U={u for i,u in enumerate(keys) if mask>>i&1}
        for u in list(U):U.update(g['previous'][u])
        U.update(t for t in g['M'].values() if g['previous'][t]<=U)
        adj={u:set() for u in U}
        for a,b in g['W']:
            if a in U and b in U:adj[a].add(b);adj[b].add(a)
        while U:
            comp={next(iter(U))}
            todo=list(comp)
            while todo:
                v=todo.pop()
                for t in adj[v]-comp:comp.add(t);todo.append(t)
            U-=comp
            gap=checkcut(comp,g).bit_count()-len(comp&g['lights'])
            assert gap==sum(weights[v] for v in comp)
            best=max(gap,best)
    return best

def construct(g,C):
    """C 为极小顶点覆盖。逐根构造所有初灯的完整下降路径，在选定割处检查反号数。"""
    E=g['E'];K=g['K'];A=g['A'];W=g['W'];M=g['M'];V=g['V'];Q=g['Q']
    assert len(C)<=K
    owner={i:next(v for v in e if v in C) for i,e in enumerate(E)}
    assert set(owner.values())==C
    marked={(i,v) for i,v in owner.items()}
    spent={min(p for p in marked if p[1]==v) for v in C}
    U={A,*g['sources'],*Q.values(),*(M[z] for z in marked)}
    for v in C:U.update([V[v],*g['roots'][v]])
    cut=checkcut(U,g)
    route={}
    def emit(a,nodes,final=None):
        path=[];u=a
        for v in nodes:
            j=next(j for j in g['ports'][u] if W[j][1]==v)
            path.append(j);u=v
        if final is not None:
            j=g['ports'][u][final];path.append(j);u=W[j][1]
        while u!='D':
            j=g['ports'][u][0];path.append(j);u=W[j][1]
        assert a not in route
        route[a]=path+[len(W)]
    anchor=iter(g['sources'])
    for z in sorted(M):emit(next(anchor),[A,M[z]],0)
    for v in V:
        for r,z in zip(g['roots'][v],sorted(p for p in M if p[1]==v),strict=True):
            emit(r,[V[v],M[z]],1)
        if v in C:emit(V[v],[M[next(p for p in spent if p[1]==v)]],2)
        else:emit(V[v],[])
    for z in sorted(marked-spent)[:len(E)-K]:emit(next(anchor),[A,M[z]],2)
    assert next(anchor,None) is None
    for i,e in enumerate(E):
        other=next(x for x in e if x!=owner[i])
        emit(Q[i],[M[i,other]])
    assert set(route)==g['lights']
    # 不以可达性定理代替模拟。逐步验证每次起点的灯确实亮着。
    live=g['lights'].copy();t=0
    for start in sorted(route,key=g['levels'].get):
        for j in route[start]:
            a,b=W[j] if j<len(W) else ('D',None)
            assert a in live
            live.remove(a)
            if b is not None:live.symmetric_difference_update({b})
            t^=1<<j
    assert not live
    supply=len(g['lights']&U)
    assert (t&cut).bit_count()==supply
    assert ((t^g['visible'])&cut).bit_count()==supply+2
    return supply

def allT(g):
    # 从实际编号线生成路径掩码，再逐盏异或去重。
    routes={'D':{1<<len(g['W'])}}
    for v in sorted(g['levels'],key=g['levels'].get):
        if v=='D':continue
        routes[v]={(1<<j)^tail for j in g['ports'][v] for tail in routes[g['W'][j][1]]}
    T={0}
    for v in sorted(g['lights'],key=repr):
        T={a^b for a in T for b in routes[v]}
    if len(g['E'])==1:
        order=sorted(g['levels'],key=g['levels'].get)
        es=[(order.index(a),order.index(b)) for a,b in g['W']]
        assert T==run(len(order),es,sum(1<<order.index(v) for v in g['lights']))
    return T

def main():
    stats=Counter()
    for n in range(2,5):
        es=list(combinations(range(n),2))
        for mask in range(1,1<<len(es)):
            E=[e for j,e in enumerate(es) if mask>>j&1]
            covers=[set(Q) for sz in range(n+1) for Q in combinations(range(n),sz)
                    if all(a in Q or b in Q for a,b in E)]
            C=covers[0];tau=len(C)
            for K in range(len(E)+1):
                for par in (False,True):
                    g=build(E,K,par)
                    gap=max_excess(g)
                    assert gap==max(1,2+K-tau),(E,K,par,gap,tau)
                    stats['实例']+=1
                    if tau<=K:
                        construct(g,C)
                        stats['非封闭见证']+=1
                    else:stats['所有静态表可达']+=1
                    if n==2 or (n==3 and E==[(0,1),(1,2)]):
                        T=allT(g);N=len(T);s=g['visible']
                        J=sum((t^s) in T for t in T)
                        rank=len(g['W'])-len(g['levels'])+1
                        assert J>0 and (J<N)==(tau<=K)==(N<1<<rank)
                        print('图',E,'K',K,'平行',par,'静态',1<<rank,'可达',N,'可配对表',J)
                        stats['全表检查']+=1
    print(dict(stats))
    print('OK')
if __name__=='__main__':main()
