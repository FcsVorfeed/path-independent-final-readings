"""只改区域外的配对接线。输入 JSON 为三元子句列表，例如 [[1,1,1],[-1,-1,-1]]。
python -B -X utf8 paired.py formula.json > instance.json
仅把实际出现的变量计入。输出可交给 collision.py。"""
from collections import Counter,defaultdict
from itertools import combinations
import json,sys
from pathlib import Path
if not __debug__:raise RuntimeError('请勿关闭断言')

def physical(n,E,pairs):
    """0 为 D，辅助点从 1 开始，随后是边节点和灯。区域是最先列出的 2|E| 根线。"""
    assert sorted(x for p in pairs for x in p)==list(range(len(E)))
    assert all(set(E[x]).isdisjoint(E[y]) for x,y in pairs)
    assert len(set(tuple(sorted(e)) for e in E))==len(E)
    assert set(v for e in E for v in e)==set(range(n))
    edges=[(1+n+j,1+v) for j,e in enumerate(E) for v in e]
    edges.extend((i+1,0) for i in range(n))
    h=1+n+len(E)
    edges.extend((h+i,1+n+j) for i,p in enumerate(pairs) for j in p)
    return dict(n=h+len(pairs),D=0,edges=edges,region=list(range(2*len(E))),
                lights=list(range(h,h+len(pairs))))

def theta(yes):
    # A=0,B=1。P,Q,R 为三条内部不交的支路。
    E=[(0,2),(2,1),(0,3),(3,1),(0,4),(4,5),(5,6),(6,1)]
    pairs=([(0,7),(3,4)] if yes else [(0,3),(7,4)])+[(1,5),(2,6)]
    return physical(7,E,pairs)

def build(clauses):
    F=[tuple(c) for c in clauses];m=len(F)
    if m<1 or not all(len(c)==3 and all(type(v) is int and v!=0 for v in c) for c in F):
        raise ValueError("one or more clauses of exactly three signed nonzero variables")
    E=[];n=0
    def vertex():
        nonlocal n
        n+=1;return n-1
    def edge(a,b):
        assert a!=b
        E.append((a,b));return len(E)-1
    def route(a,b,k):
        x=[a]+[vertex() for _ in range(k-1)]+[b]
        return [edge(u,v) for u,v in zip(x,x[1:])]
    # 仅根据 m 画固定骨架。每段三条 s-t 路均为 9 边。
    p=vertex();q=vertex();last=q
    rungs=[];options=[];fixed=[]
    for i in range(4*m):
        a=[vertex() for _ in range(3)]
        b=[vertex() for _ in range(3)]
        fixed.append(edge(last,a[0]));last=b[0]
        top=[edge(a[j],a[j+1]) for j in range(2)]
        bot=[edge(b[j],b[j+1]) for j in range(2)]
        row=[route(a[j],b[j],9-2*j) for j in range(3)]
        rungs.append(row)
        options.append([top[:j]+row[j]+bot[:j][::-1] for j in range(3)])
    fixed.extend([edge(last,p),edge(p,q)])
    assert len(E)==104*m+2
    pairs=[];used=set()
    def pair(x,y):
        assert x!=y and {x,y}.isdisjoint(used) and set(E[x]).isdisjoint(E[y])
        used.update([x,y]);pairs.append((x,y))
    free=[[list(t) for t in row] for row in rungs]
    def conflict(i,a,j,b):
        pair(free[i][a].pop(0),free[j][b].pop(0))
    for i in range(4*m):
        for a,b in combinations(range(3),2):conflict(i,a,i,b)
        if i<3*m:pair(free[i][2].pop(0),free[i][2].pop())
    occ=defaultdict(list)
    for i,t in enumerate(t for clause in F for t in clause):
        occ[abs(t)].append(i)
    for group in occ.values():
        for i,j in zip(group,group[1:]+group[:1]):
            conflict(i,1,j,0)
    # 子句选项 j 要求本位为真，所有更早的文字为假，故每个真子句只有一种选法。
    for i,clause in enumerate(F):
        for j in range(3):
            for k in range(j+1):
                wrong=int((clause[k]>0)!=(j==k))
                conflict(3*m+i,j,3*i+k,wrong)
    assert len(pairs)==24*m
    singles=[x for x in range(len(E)) if x not in used]
    assert len(singles)==56*m+2
    bad=route(p,q,len(singles)+2)
    pair(bad[0],bad[-1])
    for x,y in zip(singles,bad[1:-1]):pair(x,y)
    assert n==152*m+5 and len(E)==160*m+6 and len(pairs)==80*m+3
    assert max(Counter(i for e in E for i in e).values())==3
    graph=physical(n,E,pairs)
    assert graph['n']==392*m+15
    return graph,dict(vertices=n,E=E,pairs=pairs,options=options,fixed=fixed,rungs=rungs,bad=bad)

def encoded(info,clauses,assignment):
    clauses=tuple(tuple(c) for c in clauses)
    slots=[assignment[abs(v)] for c in clauses for v in c]
    for c in clauses:
        j=next((k for k,v in enumerate(c) if assignment[abs(v)]==(v>0)),None)
        if j is None:return None
        slots.append(j)
    ids=list(info['fixed'])
    for row,j in zip(info['options'],slots):ids+=row[j]
    return sum(3<<(2*e) for e in ids)

if __name__=="__main__":
    F=json.loads(Path(sys.argv[1]).read_text('utf-8-sig'))
    print(json.dumps(build(F)[0],separators=(',',':')))
