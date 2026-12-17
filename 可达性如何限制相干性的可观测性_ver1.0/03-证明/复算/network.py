"""有限符号网络。边编号按列表顺序，出口线自动在末尾补入。
直接从点与线恢复高度、灯和合法动作。按时刻分层计数和保留所有历史是两种不同方法。
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import product
if not __debug__:
    raise RuntimeError("请勿使用 -O")

def bits(s):
    while s:
        b=s & -s
        yield b.bit_length()-1
        s ^= b

class Network:
    def __init__(self,n,wire,lamps,drain=0):
        self.n=n; self.wire=list(wire); self.drain=drain; self.lamps=lamps
        assert 0<=lamps<1<<n and 0<=drain<n
        adj=[[] for _ in range(n)]; self.touch=[0]*n
        for i,(v,w) in enumerate(wire):
            assert v!=w and 0<=v<n and 0<=w<n
            for j,k in ((v,w),(w,v)):
                self.touch[j]|=1<<i
                adj[j].append(k)
        self.exit=len(wire); self.touch[drain]|=1<<self.exit
        self.height=h=[0]*n; h[drain]=1
        q=deque([drain])
        while q:
            v=q.popleft()
            for w in adj[v]:
                if not h[w]: h[w]=h[v]+1; q.append(w)
        if not min(h): raise ValueError('网络不连通')
        self.down=[[] for _ in range(n)]
        self.ends={}
        for i,(v,w) in enumerate(wire):
            if h[v]==h[w]:continue
            if h[v]<h[w]:v,w=w,v
            self.down[v].append(i); self.ends[i]=(v,w)
        self.down[drain].append(self.exit); self.ends[self.exit]=(drain,-1)
        self.order=sorted(bits(lamps),key=lambda v:(h[v],v))
        self.time=sum(h[v] for v in self.order)
    def lit(self,s):
        return [v for v,mask in enumerate(self.touch)
                if ((s&mask).bit_count()^ (self.lamps>>v))&1]
    def choices(self,s,all_lamps=False):
        on=self.lit(s)
        if not on: return []
        if not all_lamps:on=[min(on,key=lambda v:(self.height[v],v))]
        return [e for v in on for e in self.down[v]]
    def all_stops(self):
        todo=[0]; seen={0}; terminals=set()
        while todo:
            s=todo.pop()
            opts=self.choices(s,True)
            if not opts: terminals.add(s)
            for e in opts:
                t=s^(1<<e)
                if t not in seen:seen.add(t);todo.append(t)
        return terminals
    def expand(self,chance=None):
        states={0:(1,Q(1))};D=1
        stages=[]
        for j in range(self.time):
            links={};mass=defaultdict(Q); count=Counter()
            for s,(c,p) in states.items():
                opts=self.choices(s)
                assert sum(self.height[v] for v in self.lit(s))==self.time-j
                assert len(opts)>0
                w=[Q(1,len(opts)) for _ in opts] if chance is None else chance(s,opts)
                assert len(w)==len(opts) and min(w)>0 and sum(w)==1
                links[s]={}
                for e,prob in zip(opts,w):
                    t=s^(1<<e)
                    links[s][t]=prob
                    mass[t]+=p*prob
                    count[t]+=c
            stages.append(links)
            states={t:(count[t],mass[t]) for t in count}
            assert sum(mass.values())==1
            D=max(D,max(count.values()))
        assert all(not self.lit(s) for s in states)
        assert max(x[0] for x in states.values())==D
        return stages,states,D
    def enumerate(self,chance=None):
        def go(s,j,seq,p):
            opts=self.choices(s)
            if not opts:
                assert j==self.time
                yield s,seq,p
            else:
                law=chance(s,opts) if chance else [Q(1,len(opts))]*len(opts)
                for e,w in zip(opts,law):
                    yield from go(s^(1<<e),j+1,seq+(e,),p*w)
        return go(0,0,(),Q(1))
    def path_groups(self):
        # 独立地从初亮点递归列出完整路径，不检查中间线态。
        def desc(v):
            if v<0: yield ();return
            for e in self.down[v]:
                for tail in desc(self.ends[e][1]): yield (e,)+tail
        by=defaultdict(set); real=Counter()
        for row in product(*(tuple(desc(v)) for v in self.order)):
            ends=tuple(self.ends[e] for path in row for e in path)
            s=0
            for path in row:
                for e in path:s^=1<<e
            by[s].add(ends);real[s]+=1
        return by,real

def serial(ds,tail=0,extra=0):
    """ds 是各段支路数。tail 条确定线放在最后一段之前。
    初灯位于链首，另在尾段上游的最近 extra 个点点亮。"""
    assert 0<=extra<=tail and min(ds)>=1
    wire=[];blocks=[];v=0;n=1;fixed=[];lamps=1
    for j,d in enumerate(ds):
        if j==len(ds)-1:
            for k in range(tail):
                fixed.append(len(wire));wire.append((v,n))
                if k>=tail-extra:lamps|=1<<n
                v=n;n+=1
        nxt=n+d;cell=[]
        for k in range(d):
            cell.append((len(wire),len(wire)+1))
            wire.extend([(v,n+k),(n+k,nxt)])
        n=nxt+1;v=nxt
        blocks.append(cell)
    return Network(n,wire,lamps,drain=v),blocks,fixed

def branch_word(s,block):
    k=0
    for i,(a,b) in enumerate(block):
        assert ((s>>a)^(s>>b))&1==0
        k|=((s>>a)&1)<<i
    return k
