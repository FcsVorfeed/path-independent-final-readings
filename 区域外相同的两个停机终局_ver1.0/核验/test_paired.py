"""检验固定骨架。验证路径与计数等式，对小实例另查全部物理圈空间。"""
from collision import Network,basis,bits,mask,subspace
from paired import theta,build,encoded
from test_collision import direct
from itertools import product
from collections import Counter
from random import Random
from pathlib import Path
import json
if not __debug__:raise RuntimeError("不要关闭断言")

def tiny():
    for truth in (True,False):
        d=theta(truth)
        saved=json.loads(Path(__file__).with_name('换线'+('有' if truth else '无')+'.json').read_text('utf-8-sig'))
        assert json.loads(json.dumps(d))==saved
        g=Network(d['n'],d['edges'],d['lights'])
        S=mask(d['region'])
        T,A=direct(g.n,g.edges,g.lights,g.D)
        pairs=Counter(x^y for x in T for y in T if x<y and not (x^y)&~S)
        assert len(T)==256 and A==g.A and pairs==({255:8} if truth else {})
        assert g.solve(S)['exists']==truth
        print('20 点例',truth,'终局',len(T),'非零掩码与无序对数',dict(pairs))

def truth_masks(info,F):
    variables=sorted({abs(x) for c in F for x in c})
    masks=set()
    for bits0 in product((0,1),repeat=len(variables)):
        a=dict(zip(variables,bits0))
        ok=all(any(a[abs(v)]==(v>0) for v in c) for c in F)
        x=encoded(info,F,a)
        assert x==encoded(info,(iter(c) for c in F),a)
        if not ok:
            assert x is None
            continue
        assert x and x not in masks and x.bit_count()==80*len(F)+4
        masks.add(x)
    return masks

def paired_masks(info):
    # 不使用文字或变量，从真实的“同灯二选一”冲突恢复合法分支。
    color={e:i for i,P in enumerate(info['pairs']) for e in P}
    rows=info['options']
    def walk(i,seen,edges):
        if i==len(rows):
            yield sum(3<<(2*j) for j in edges)
            return
        for branch in rows[i]:
            c={color[j] for j in branch}
            if len(c)<len(branch) or seen&c:continue
            yield from walk(i+1,seen|c,edges+branch)
    fixed=info['fixed']
    return set(walk(0,{color[j] for j in fixed},list(fixed)))

def physical_masks(graph):
    # 未调用构造器中的任何槽位或颜色数据，只由物理图恢复哪些峰共享一盏灯。
    g=Network(graph['n'],graph['edges'],graph['lights'])
    S=mask(graph['region'])
    assert all(g.paths[v]==4 and not g.cover(v) for v in g.lights)
    choices={v:i for i in g.lights for v,_ in g.down[i]}
    up=[choices[g.arcs[j][0]] for j in range(len(graph['region']))]
    base=basis(g.edges,S)
    accepted=set();count=0
    for c in subspace(base):
        count+=1;freq={}
        for j in bits(c):
            i=up[j]
            freq[i]=freq.get(i,0)+1
            if freq[i]>2:break
        else:accepted.add(c)
    return accepted,count

def cases():
    rng=Random(14821);stats=Counter();skeleton={}
    sample=[[(1,1,1)],[(1,-1,1)],[(1,2,3)],[(1,1,1),(-1,-1,-1)],[(1,1,1),(1,1,1)],[(1,2,3),(-1,-2,3)]]
    for _ in range(160):
        n=rng.randint(1,6)
        sample.append([tuple(rng.choice([-1,1])*rng.randint(1,n) for _ in range(3)) for _ in range(rng.randint(1,5))])
    for t,F in enumerate(sample):
        d,i=build(F);m=len(F)
        g=Network(d['n'],d['edges'],d['lights'])
        S=mask(d['region'])
        constant=d['edges'][:len(d['region'])+i['vertices']]
        assert skeleton.setdefault(m,constant)==constant
        assert g.A==(1<<len(g.edges))-1
        assert g.outside_load(S)==2 and len(basis(g.edges,S))==8*m+2
        expected=truth_masks(i,F)
        assert paired_masks(i)==expected
        stats['公式']+=1;stats['解与不同差']+=len(expected)
        if not expected:stats['无解']+=1
        if t<6:
            actual,count=physical_masks(d)
            assert actual==expected
            stats['全圈空间物理掩码']+=count
            print(F,'点数',g.n,'排除零差前圈维数',8*m+2,'解数',len(expected),'枚举非零掩码',count,flush=True)
            if m==1:
                # 通用整数流逐个核对，并运行通用求解器。
                result={x for x in subspace(basis(g.edges,S)) if g.flow(x)[0] is not None}
                assert result==expected and g.solve(S)['exists']==bool(expected)
                stats['全掩码流核对']+=count
        for C in sorted(expected)[:2]:
            assert g.certificate(C)['exists']
            stats['双运行重放']+=1
    print(dict(stats))
if __name__=='__main__':
    tiny()
    cases()
    print('OK')
