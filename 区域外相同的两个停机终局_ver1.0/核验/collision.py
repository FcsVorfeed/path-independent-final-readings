"""同一初态下两张停机表能否仅在 S 内不同。仅用 Python 标准库。
python -B -X utf8 collision.py case.json [--shortest] [--mask 2,3,4,5]
顶点与内线从 0 编号。灯集是初态，不必等同固定负入口集合。
证书使用相对初值的翻线位，-1 是唯一出口。支持平行边，不允许自环。
"""
from collections import deque
import argparse, json
from pathlib import Path

def bits(x):
    if x<0: raise ValueError("mask must be nonnegative")
    while x:
        t=x&-x
        yield t.bit_length()-1
        x-=t

def mask(values):
    a=0
    for i in values:
        if type(i) is not int or i<0: raise ValueError("negative or nonintegral index")
        a|=1<<i
    return a

def supply(n, arcs, balances):
    """无容量上界的非负整数流。失败时给出一个无入边且总供给为负的集合。"""
    assert sum(balances)==0
    total=sum(x for x in balances if x>0)
    graph=[[] for _ in range(n+2)]
    def link(u,v,c):
        a=[v,c,None]; b=[u,0,a]; a[2]=b
        graph[u].append(a); graph[v].append(b)
        return b
    back={j:link(u,v,total+1) for j,u,v in arcs}
    source,sink=n,n+1
    for i,x in enumerate(balances):
        if x>0:link(source,i,x)
        if x<0:link(i,sink,-x)
    sent=0
    while sent<total:
        q=deque([source]);parent={source:None}
        while q and sink not in parent:
            u=q.popleft()
            for a in graph[u]:
                if a[1] and a[0] not in parent:
                    parent[a[0]]=a
                    q.append(a[0])
        if sink not in parent:
            U=[i for i in range(n) if i not in parent]
            assert sum(balances[i] for i in U)<0
            return None,U
        z=total
        v=sink
        while v!=source:
            a=parent[v];z=min(a[1],z);v=a[2][0]
        v=sink
        while v!=source:
            a=parent[v];a[1]-=z;a[2][1]+=z;v=a[2][0]
        sent+=z
    return {j:b[1] for j,b in back.items()},None

def basis(edges,allowed):
    """带边标号的生成森林。每根非树边给出一个基本圈，含二边圈。"""
    adj={}
    for j in bits(allowed):
        u,v=edges[j]
        adj.setdefault(u,[]).append((v,j))
        adj.setdefault(v,[]).append((u,j))
    path={}; tree=0
    for s in adj:
        if s in path:continue
        path[s]=0
        stack=[s]
        while stack:
            u=stack.pop()
            for v,j in adj[u]:
                if v not in path:
                    tree|=1<<j
                    path[v]=path[u]^(1<<j)
                    stack.append(v)
    return [(1<<j)^path[edges[j][0]]^path[edges[j][1]] for j in bits(allowed^tree)]

def kernel(cols,S):
    """消去区外坐标，保留完整向量。必须排除仅给出零向量的线性依赖。"""
    piv={}
    for w in cols:
        while w&~S:
            i=(w&~S).bit_length()-1
            if i not in piv:
                piv[i]=w;break
            w^=piv[i]
        else:
            if w:return w
    return None

def subspace(b):
    w=0
    for i in range(1,1<<len(b)):
        w^=b[(i&-i).bit_length()-1]
        yield w

class Network:
    def __init__(self,n,edges,lights,D=0):
        if type(n) is not int or n<1:raise ValueError("bad vertex count")
        self.n=n;self.D=D
        self.edges=[tuple(x) for x in edges]
        self.lights=sorted(set(lights))
        adj=[[] for _ in range(n)]
        def valid(i):return type(i) is int and 0<=i<n
        if not all(valid(i) for i in [D]+self.lights):raise ValueError("bad source")
        for u,v in self.edges:
            if not(valid(u) and valid(v)) or u==v:raise ValueError("bad edge")
            adj[u].append(v);adj[v].append(u)
        h=[0]*n;h[D]=1;q=deque([D])
        while q:
            u=q.popleft()
            for v in adj[u]:
                if not h[v]:h[v]=h[u]+1;q.append(v)
        if not all(h):raise ValueError("graph must be connected")
        self.h=h
        self.order=sorted(range(n),key=h.__getitem__)
        self.arcs={};self.down=[[] for _ in range(n)]
        for j,(u,v) in enumerate(self.edges):
            if h[u]==h[v]:continue
            if h[u]<h[v]:u,v=v,u
            self.down[u].append((v,j));self.arcs[j]=(u,v)
        self.cone=cone=[0]*n
        self.paths=num=[0]*n;num[D]=1
        for u in self.order:
            for v,j in self.down[u]:
                cone[u]|=(1<<j)|cone[v]
                num[u]=min(5,num[u]+num[v])
        self.A=0
        for v in self.lights:self.A|=cone[v]

    def valid(self,x):
        if x<0 or x.bit_length()>len(self.edges):raise ValueError("bad wire mask")

    def outside_load(self,S):
        dp=[0]*self.n
        for u in self.order:
            for v,j in self.down[u]:
                dp[u]=max(dp[u],dp[v]+int(not(S>>j&1)))
        return max((dp[u] for u in self.lights),default=0)

    def outside_witness(self,S):
        """每条初灯路径至多一根区外内线时，用灯与区外标签的二部图。"""
        assert self.outside_load(S)<=1
        # 每个可达点只保留每个标签的一条后缀。重复标签可直接给出两条完整路径之差。
        suffix=[{} for _ in range(self.n)]
        suffix[self.D][0]=0
        for u in self.order:
            for v,j in self.down[u]:
                if not (self.A>>j&1):continue
                for w in suffix[v].values():
                    p=w|(1<<j); label=p&~S
                    if label in suffix[u]:return p^suffix[u][label]
                    suffix[u][label]=p
        edges=[];vec=[]
        for v in self.lights:
            for label,p in suffix[v].items():
                edges.append((("lamp",v),("tag",label)))
                vec.append(p)
        for cycle in basis(edges,(1<<len(edges))-1):
            z=0
            for j in bits(cycle):z^=vec[j]
            if z:return z
        return None

    def cover(self,v,k=3):
        """从 v 出发的 k 条完整路径能否覆盖其所有下降内线，允许重复。"""
        if k<1:raise ValueError("positive k needed")
        a=[0]*self.n;a[v]+=k;a[self.D]-=k
        arcs=[]
        for j in bits(self.cone[v]):
            x,y=self.arcs[j]
            a[x]-=1;a[y]+=1;arcs.append((j,x,y))
        return supply(self.n,arcs,a)[0] is not None

    def flow(self,C,q=1):
        """q 对终局的总差是否为 C。失败时返回原因，成功时返回计数流。"""
        self.valid(C)
        if type(q) is not int or q<0:raise ValueError("bad number of pairs")
        if C&~self.A:return None,dict(reason="inactive",edges=list(bits(C&~self.A)))
        a=[0]*self.n
        for j in bits(C):
            u,v=self.arcs[j]
            a[u]-=1;a[v]+=1
        if any(z%2 for z in a):return None,dict(reason="odd degree",vertices=[i for i,z in enumerate(a) if z%2])
        a=[z//2 for z in a]
        for u in self.lights:a[u]+=q
        a[self.D]-=q*len(self.lights)
        g,U=supply(self.n,[(j,*self.arcs[j]) for j in bits(self.A)],a)
        if U is not None:
            V=set(U)
            cross=[j for j in bits(C) if self.arcs[j][0] in V and self.arcs[j][1] not in V]
            b=len(V.intersection(self.lights))
            assert self.D not in V and len(cross)>2*q*b
            assert not any(self.arcs[j][0] not in V and self.arcs[j][1] in V for j in bits(self.A))
            return None,dict(reason="cut",U=U,cross=cross,lights=b,limit=2*q*b)
        return {j:2*t+(C>>j&1) for j,t in g.items()},None

    def certificate(self,C):
        """把整数流拆成两次真实运行。选择最近初灯，逐条核对可走性。"""
        f,err=self.flow(C)
        if err:return dict(exists=False,**err)
        if not C:return dict(exists=False,reason="zero difference")
        runs=[];outs=[]
        for _ in range(2):
            instructions=[];t=0
            for x in sorted(self.lights,key=self.h.__getitem__):
                while x!=self.D:
                    v,j=next((v,j) for v,j in self.down[x] if f.get(j,0))
                    f[j]-=1;instructions.append(j)
                    t^=1<<j;x=v
                instructions.append(-1)
            assert self.replay(instructions)==(t,len(self.lights)%2)
            outs.append(t)
            runs.append(dict(steps=instructions,flipped=list(bits(t)),output_flip=len(self.lights)%2))
        assert not any(f.values()) and outs[0]^outs[1]==C
        return dict(exists=True,difference=list(bits(C)),runs=runs)

    def replay(self,steps):
        """从灯位重放逐次动作，不使用流量或路径分解。"""
        on=set(self.lights);t=0;out=0
        for j in steps:
            if j==-1:
                if self.D not in on:raise ValueError("port is dark")
                on.remove(self.D);out^=1
            else:
                u,v=self.arcs[j]
                if u not in on:raise ValueError("dark vertex")
                on.remove(u);on.symmetric_difference_update([v]);t^=1<<j
        if on:raise ValueError("not terminal")
        return t,out

    def pair_count(self,C):
        self.valid(C)
        if not C:return 0
        hi=C.bit_count()
        if self.flow(C,hi)[0] is None:return None
        lo=0
        while hi-lo>1:
            mid=(lo+hi)//2
            if self.flow(C,mid)[0] is None:lo=mid
            else:hi=mid
        return hi

    def safe_space(self):
        """最大匹配后逐列替换，返回可实现的独立列向量及余维。"""
        # 每个可达非出口点选一根下行树边。ref[u] 为从 u 走树的全后缀。
        tree=0;ref=[0]*self.n
        for u in self.order:
            if self.down[u]:
                v,j=self.down[u][0]
                ref[u]=(1<<j)|ref[v]
                if self.A>>j&1:tree|=1<<j
        axes=list(bits(self.A^tree))
        free=0;bad=[]
        for i in self.lights:
            if self.paths[i]<=3 or self.cover(i):free|=self.cone[i]
            else:bad.append(i)
        allowed={j:[(i,d) for i in bad if self.cone[i]>>j&1 for d in (0,1)]
                 for j in axes if not (free>>j&1)}
        # 增广路。好灯可独自承担本锥全部列，其余每灯有两个槽位。
        owner={};used={}
        for j in allowed:
            q=deque([j]);prev={};found=None
            while q and found is None:
                e=q.popleft()
                for slot in allowed[e]:
                    if slot in prev:continue
                    prev[slot]=e
                    if slot not in used:
                        found=slot;break
                    q.append(used[slot])
            while found is not None:
                e=prev[found]
                old=owner.get(e)
                owner[e]=found;used[found]=e
                found=old
        cols={}
        for j in axes:
            if free>>j&1 or j in owner:
                u,v=self.arcs[j]
                cols[j]=(1<<j)^ref[u]^ref[v]
        # 不直接把两条基本圈相加。对同灯统一用 ref[i] 为参照。
        for j,(i,_) in owner.items():
            target,_=self.arcs[j]
            q=deque([i]);prefix={i:0}
            while target not in prefix:
                v=q.popleft()
                for w,e in self.down[v]:
                    if w not in prefix:
                        prefix[w]=prefix[v]|(1<<e)
                        q.append(w)
            left=prefix[target]^ref[target]^ref[i]
            right=cols[j]^left
            piv={}
            def reduce_word(x):
                while x and x.bit_length() in piv:x^=piv[x.bit_length()]
                return x
            for e,w in cols.items():
                if e!=j:
                    x=reduce_word(w)
                    assert x
                    piv[x.bit_length()]=x
            cols[j]=left if reduce_word(left) else right
            assert reduce_word(cols[j])
        return list(cols.values()),len(axes)-len(cols)

    def chordless_list(self,S):
        """在每对相邻边至多属于一条无弦圈时给出完整清单；不满足则返回 None。"""
        from itertools import combinations
        adj={}
        for j in bits(S&self.A):
            a,b=self.edges[j]
            if b in adj.setdefault(a,{}):return None
            adj[a][b]=j
            adj.setdefault(b,{})[a]=j
        def shortest(x,y,ban):
            q=deque([x]);prev={x:None}
            while q:
                v=q.popleft()
                if v==y:
                    internal=set();p=0
                    while v!=x:
                        u=prev[v];p|=1<<adj[u][v]
                        if u!=x:internal.add(u)
                        v=u
                    return p,internal
                for u in adj[v]:
                    if u not in ban and u not in prev:
                        prev[u]=v;q.append(u)
            return None
        cycles=set()
        for v,row in adj.items():
            for x,y in combinations(row,2):
                ban=({v}|set(row))-{x,y}
                first=shortest(x,y,ban)
                if not first:continue
                path,internal=first
                # 不同无弦路必漏掉最短路的某个内点。删点后最短路仍是原图诱导路。
                if any(shortest(x,y,ban|{u}) is not None for u in internal):return None
                cycles.add(path|(1<<row[x])|(1<<row[y]))
        return sorted(cycles,key=lambda c:(c.bit_count(),c))

    def solve(self,S,shortest=False):
        """返回双运行或否定判定。一般情形是指数算法，--shortest 保证最小差。"""
        self.valid(S)
        base=basis(self.edges,S&self.A)
        k=len(base)
        def result(method,C=None,**kw):
            r=self.certificate(C) if C else dict(exists=False)
            assert not C or (r['exists'] and not C&~S)
            return dict(method=method,rank=k,**kw,**r)
        if not k:return result("forest")
        if not shortest:
            if max(self.h)<=3:return result("height<=3",base[0])
            if self.outside_load(S)<=1:
                c=self.outside_witness(S)
                assert c
                return result("outside<=1",c)
            if all(self.paths[v]<=3 for v in self.lights):return result("routes<=3",base[0])
            if all(self.cover(v) for v in self.lights):return result("cover<=3",base[0])
            for c in base:
                if self.flow(c)[0] is not None:return result("fundamental",c)
            cols,delta=self.safe_space()
            c=kernel(cols,S)
            if c:return result("safe-space",c,deficit=delta)
            assert k<=delta
        if k>=2:
            candidates=self.chordless_list(S)
            if candidates is not None:
                for c in candidates:
                    if self.flow(c)[0] is not None:return result("chordless",c)
                return result("chordless")
        best=None
        for c in subspace(base):
            if best and c.bit_count()>=best.bit_count():continue
            if self.flow(c)[0] is not None:
                best=c
                if not shortest:break
        return result("shortest",best) if shortest else result("cycle-space",best,deficit=delta)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("--shortest",action="store_true")
    parser.add_argument("--mask",help="comma-separated wire IDs")
    args=parser.parse_args()
    data=json.loads(args.input.read_text("utf-8-sig"))
    net=Network(data["n"],data["edges"],data["lights"],data.get("D",0))
    S=mask(data["region"]);net.valid(S)
    if args.mask is None:ans=net.solve(S,args.shortest)
    else:
        C=mask(map(int,args.mask.split(',')))
        if C&~S:parser.error("mask not inside region")
        ans=net.certificate(C);ans["min_pairs"]=net.pair_count(C)
    print(json.dumps(ans,ensure_ascii=False,indent=2))

if __name__=="__main__":main()
