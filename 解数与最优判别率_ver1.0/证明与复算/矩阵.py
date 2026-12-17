"""从真实网络逐步翻线，由可见串与隐藏串构造偏迹，独立核对最优成功率。
需要 NumPy。按顶层出线分块，避免在大的全空间构造密集矩阵。"""
from 接线 import Net,connect,calibrate,share,expected,rank,formula_value
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict,Counter
import numpy as np
if not __debug__:raise RuntimeError('必须保留断言')

def dfs(w):
    edges=w['visible']+w['hidden']
    adj=[[] for _ in range(w['vertices'])]
    for i,(u,v) in enumerate(edges):
        adj[u].append((i,1<<v))
    adj[0]=[(len(edges),0)]
    todo=[(sum(1<<v for v in w['initial_lamps']),0)]
    seen=set();done=set()
    while todo:
        b,word=todo.pop()
        if (b,word) in seen:continue
        seen.add((b,word))
        if b==0:done.add(word)
        seen_key=b
        while b:
            bit=b&-b; b-=bit
            v=bit.bit_length()-1
            for i,mask in adj[v]:todo.append(((seen_key^bit)^mask,word^(1<<i)))
    return done

def state(g):
    w=g.four();edges=w['visible']+w['hidden']
    ix={edge:j for j,edge in enumerate(edges)}
    r=len(g.pairs)
    out={}
    for z in product((0,1),repeat=max(g.ctr)+1):
        M=g.sample(z)
        vals=set()
        for b in product((0,1),repeat=r):
            s=0
            for j,top in enumerate(w['initial_lamps']):
                edge=4*j+2*M[j]+b[j]
                u,v=edges[edge]
                s^=(1<<ix[top,u])^(1<<edge)^(1<<ix[v,0])^(1<<len(edges))
            vals.add(s)
        assert len(vals)==1<<r and M not in out
        out[M]=vals
    if r<=4:
        valid=dfs(w);allwords=set().union(*out.values())
        assert len(valid)==4**r and allwords<=valid
        assert (allwords==valid)==(len(out)==1<<r)
    return out

def measure(g,expect,title):
    r=len(g.pairs);labels=4*r
    ms=state(g)
    # 块内可见位按端点二进制顺序排列。每个被选中的 10/01 子空间上
    # Bell 符号基是 Hadamard 基。未选中的 00 不影响两态之差。
    H=np.array([[1.]])
    for _ in range(r):H=np.kron(H,np.array([[1.,1.],[1.,-1.]])/np.sqrt(2))
    p=0;worst=0
    for M,vals in ms.items():
        seen={w&((1<<labels)-1):w>>labels for w in vals}
        tags=[seen[sum(1<<(4*i+2*M[i]+j) for i,j in enumerate(b))]
              for b in product((0,1),repeat=r)]
        diff=(np.equal.outer(tags,tags).astype(float)-np.eye(2**r))/2**r
        d=abs(np.linalg.eigvalsh(diff)).sum()/2
        bell=H@diff@H.T
        classical=abs(bell.diagonal()).sum()/2
        worst=max(worst,abs(d-classical),abs(d-(1-2.**-rank(g.edges(M)))))
        p+=((1+d)/2)/len(ms)
    assert abs(p-float(expect))<1e-11 and worst<1e-11
    print(title,'颜色',r,'选边块',len(ms),'可见终局',len(ms)*2**r,'P',expect,'Bell与谱最大差',float(worst))
    return len(ms)

if __name__=='__main__':
    cnt=0
    for expr in [1,('&',1,('!',1)),('|',1,('!',1)),('|',1,2),('|',('&',1,2),('!',1))]:
        n=2 if '2' in str(expr) else 1
        s=sum(formula_value(expr,b) for b in product((0,1),repeat=n))
        cnt+=measure(share(n,expr),Q(1,2)+Q(s,4*2**n),str(expr))
    cnt+=measure(share(1,1,2),Q(11,16),'共享 x 走两份')
    g=Net();x,t,f=g.vertex(),g.vertex(),g.vertex()
    g.pair((x,f),(x,t));connect(g,x,t,True)
    cnt+=measure(g,Q(3,4),'三色接线居中')
    for T in (1,2):
        g,pr=calibrate(1,[],T)
        cnt+=measure(g,expected(2,pr),'公平全表，1 个自由变量，T='+str(T))
    print('共检查选边块',cnt)
    print('OK')
