"""解数与最优判别率 ver1.0。只用 Python 标准库。每个颜色有两条按编号区分的边。
calibrate 接收 3-CNF、整数 T 与有理数 tau，导出完整的公平独立选边图。
share 接收树形公式，重复变量共用一个公平控制位。所有变量编号从 1 开始。
示例见 检查接线.py。不要开启 -O。"""
from fractions import Fraction as Q
from itertools import combinations,product
from dataclasses import dataclass,field
if not __debug__:raise RuntimeError('禁止关闭断言')

@dataclass
class Net:
    count:int=0
    pairs:list=field(default_factory=list)
    ctr:list=field(default_factory=list)
    def vertex(self):
        self.count+=1
        return self.count-1
    def pair(self,e,f=None,ctrl=None):
        if f is None:f=e
        assert all(u!=v and 0<=min(u,v)<=max(u,v)<self.count for u,v in (e,f))
        self.pairs.append((e,f))
        self.ctr.append(len(self.ctr) if ctrl is None else ctrl)
    def sample(self,b):
        return tuple(b[i] for i in self.ctr)
    def four(self):
        # 顶点重新编号。0 = D。每一对可见位按 色、边、端点 的顺序排列。
        used=sorted({u for pair in self.pairs for e in pair for u in e})
        idx={u:i+1 for i,u in enumerate(used)}
        a=len(idx)+1
        r=len(self.pairs); top=a+2*r
        vis=[(a+2*i+j,idx[u]) for i,p in enumerate(self.pairs)
             for j,e in enumerate(p) for u in e]
        hid=[(idx[u],0) for u in used]+[(top+i,a+2*i+j) for i in range(r) for j in range(2)]
        assert len(set(vis+hid))==len(vis+hid)
        return dict(visible=vis,hidden=hid,initial_lamps=list(range(top,top+r)),
                    D=0,control=list(self.ctr),vertices=top+r)
    def edges(self,b):
        return [p[j] for j,p in zip(b,self.pairs,strict=True)]

def rank(edges):
    # 并查集，只按端点计算，不查询公式。
    parent={}
    def root(x):
        parent.setdefault(x,x)
        while x!=parent[x]:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    k=0
    for u,v in edges:
        a,b=root(u),root(v)
        if a==b:k+=1
        else:parent[b]=a
    return k

def open_cnf(n,clauses):
    """等长辅助图去掉闭合边及其孤边。返回图、首、尾、支路总长度。"""
    clauses=tuple(map(tuple,clauses))
    assert type(n) is int and n>=1
    assert all(len(c)<=3 and all(type(x) is int and 1<=abs(x)<=n for x in c) for c in clauses)
    if () in clauses:clauses=((1,),(-1,))
    rows=[[{i:0},{i:1}] for i in range(1,n+1)]
    for clause in clauses:
        vs=sorted({abs(x) for x in clause})
        row=[]
        for bits in product((0,1),repeat=len(vs)):
            d=dict(zip(vs,bits))
            if any(d[abs(x)]==(x>0) for x in clause):row.append(d)
        rows.append(row)
    plan=[[[] for _ in row] for row in rows]
    colors=[]
    def fresh():
        colors.append([])
        return len(colors)-1
    def conflict(r,s):
        k=fresh(); r.append(k); s.append(k)
    for i,row in enumerate(rows):
        for r,s in combinations(plan[i],2):conflict(r,s)
        if i>=n:
            for j,d in enumerate(row):
                for v,b in d.items():conflict(plan[i][j],plan[v-1][1-b])
    g=Net()
    chain=[g.vertex() for _ in range(len(plan)+1)]
    ell=0
    for i,row in enumerate(plan):
        width=max(2,max(map(len,row)))
        ell+=width
        for route in row:
            while len(route)<width:route.append(fresh())
            v=chain[i]
            for j,k in enumerate(route):
                w=chain[i+1] if j+1==width else g.vertex()
                colors[k].append((v,w));v=w
    for pair in colors:
        if len(pair)==1:pair.append((g.vertex(),g.vertex()))
        assert len(pair)==2
        g.pair(*pair)
    return g,chain[0],chain[-1],ell

def lt(g,a,width,yes):
    """返回入口。均匀 width 位整数小于 a 时，入口与 yes 相连。"""
    assert 0<=a<=1<<width and width>=1
    no=g.vertex();cont=no
    for i in range(width):
        v=g.vertex()
        if a==1<<width:zero=one=yes
        elif a>>i&1:zero,one=yes,cont
        else:zero,one=cont,no
        g.pair((v,zero),(v,one))
        cont=v
    return cont

def connect(g,s,t,bridge=False):
    """把森林的端口接到闭合边或 3/4 附近的三色构造。"""
    if bridge:
        c=g.vertex();d=g.vertex()
        g.pair((s,c))
        g.pair((s,c),(s,t))
        g.pair((c,t),(c,d))
    else:g.pair((s,t))

def calibrate(n,clauses,T,tau=Q(5,8)):
    """返回 (Net, 参数字典)。构造路径中不求满足解数。"""
    assert type(T) is int and 0<=T<=2**n
    assert isinstance(tau,Q) and Q(1,2)<tau<1
    g,x,t,ell=open_cnf(n,clauses)
    h=0
    while tau>1-Q(1,2**(h+2)):h+=1
    bridge=tau==1-Q(1,2**(h+2))
    low=1-Q(1,2**(h+1))
    goal=Q(1,2) if bridge else (tau-low)*2**(h+2)
    assert 0<goal<1
    d=0; u=goal
    while u>Q(1,2):u=2*u-1;d+=1
    while (u*2**(ell+1))//1<T or (u.denominator.bit_count()==1 and 2**(ell+1)<u.denominator):
        y=g.vertex()
        g.pair((y,x),(g.vertex(),g.vertex()))
        x=y;ell+=1
    B=2**(ell+1)
    a=(B*u)//1-T
    assert 0<=a<=B//2
    w=lt(g,a,ell,t)
    start=g.vertex()
    g.pair((start,x),(start,w))
    for _ in range(d):
        v=g.vertex()
        g.pair((v,t),(v,start))
        start=v
    connect(g,start,t,bridge)
    for _ in range(h):
        edge=g.vertex(),g.vertex()
        g.pair(edge);g.pair(edge)
    return g,dict(h=h,d=d,bridge=bridge,L=ell+1,a=a,u=u)

def expected(s,pr):
    v=Q(s+pr['a'],1<<pr['L'])
    p=1-(1-v)/2**pr['d']
    return 1-(Q(5,8)-p/4 if pr['bridge'] else 1-p/2)/2**(pr['h']+1)

def formula_value(expr,b):
    if type(expr) is int:return b[expr-1]
    if expr[0]=='!':return 1-formula_value(expr[1],b)
    a=formula_value(expr[1],b); c=formula_value(expr[2],b)
    return a*c if expr[0]=='&' else max(a,c)

def share(n,expr,lanes=1):
    """任意二叉公式。! 为一元否定，& 和 | 为二元联结词。第 j 份闭合边有独立控制位 n+j。"""
    assert type(n) is int and n>=1 and type(lanes) is int and lanes>0
    used=set();g=Net()
    def wire(u,t,f):
        if type(u) is int:
            assert 1<=u<=n
            v=g.vertex();g.pair((v,f),(v,t),u-1);used.add(u)
            return v
        if u[0]=='!':
            assert len(u)==2
            return wire(u[1],f,t)
        assert len(u)==3 and u[0] in ('&','|')
        right=wire(u[2],t,f)
        return wire(u[1],right,f) if u[0]=='&' else wire(u[1],t,right)
    for j in range(lanes):
        yes=g.vertex();no=g.vertex()
        entry=wire(expr,yes,no)
        g.pair((yes,entry),ctrl=n+j)
    for u in sorted(set(range(1,n+1))-used):
        g.pair((g.vertex(),g.vertex()),(g.vertex(),g.vertex()),u-1)
    assert set(g.ctr)==set(range(n+lanes))
    return g

