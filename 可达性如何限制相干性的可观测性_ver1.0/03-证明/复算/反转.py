"""20 点网络。逐条走完，按分数核算，构造每个终局中的可逆记录旋转，
再直接从计算基偏迹。不把手算的施密特秩当输入。Python + NumPy。"""
from network import Network,serial,branch_word
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product
import numpy as np

up=(Q(1),Q(2,3),Q(3,4),Q(1,2),Q(1,4),Q(0))

def probabilities():
    w={0:Q(1)}; c={0:1}
    for n in range(1,6):
        u=defaultdict(Q); z=Counter()
        for y in w:
            j=y.bit_count()
            for i in range(5):
                p=(1-up[j])/j if y>>i&1 else up[j]/(5-j)
                u[y^(1<<i)]+=w[y]*p
                z[y^(1<<i)]+=c[y]
        assert sum(u.values())==1
        w,c=u,z
        print('乙区第',n,'次以后。行内为 负支路数,每表概率,每表路线数,该类表数')
        for (j,v,k),num in sorted(Counter((y.bit_count(),w[y],c[y]) for y in w).items()):
            print('   ',j,str(v),k,num)
    assert set(w.values())=={Q(1,16)}

def check(num):
    g,blocks,connector=serial((2,2,2,5),4,num-1)
    assert g.n==20 and len(g.wire)==26 and g.time=={1:13,5:31}[num]
    def law(s,opts):
        if len(opts)!=5:return [Q(1,len(opts))]*len(opts)
        assert opts==[a for a,b in blocks[-1]]
        j=sum((s>>e)&1 for e in opts)
        return [(1-up[j])/j if (s>>e)&1 else up[j]/(5-j) for e in opts]
    stages,stops,D=g.expand(law)
    T=len(stops)
    assert set(s[1] for s in stops.values())=={Q(1,T)}
    assert {s>>g.exit for s in stops}=={1}
    fixed={tuple(s>>j&1 for j in connector) for s in stops}
    assert fixed==({(1,1,1,1)} if num==1 else {(1,0,1,0)})
    paths=defaultdict(list)
    for s,h,q in g.enumerate(law): paths[s].append(q)
    assert sum(map(len,paths.values()))==8*5**num
    assert {s:(len(r),sum(r)) for s,r in paths.items()}==stops
    assert D=={1:1,5:241}[num]
    # 比对另一种枚举法。按路径直接算异或。
    by,c=g.path_groups()
    assert c==Counter({s:n for s,(n,p) in stops.items()})
    assert set(stops)==g.all_stops()
    print('\n初灯',num,'点',g.n,'内线',len(g.wire),'最近优先步数',g.time,
          '完整历史',sum(c.values()),'终局',T,'强规则最小维数',D,'连接线',fixed)
    untagged={};raw={}
    for s,weights in paths.items():
        v=np.zeros(D,float)
        v[:len(weights)]=np.sqrt([float(x) for x in weights])
        raw[s]=v.copy()
        # 每个真实送达的分支对应一个正交标签。按终局做 Householder 反射，
        # 使合成向量回到同一初始记忆方向。反射保留正交性，不做后选择。
        u=v.copy(); u[0]-=np.linalg.norm(v)
        if np.linalg.norm(u)>1e-14:
            u/=np.linalg.norm(u)
            assert abs(u@u-1)<1e-13
            v=v-2*u*(u@v)
        assert np.linalg.norm(v[1:])<1e-12 and abs(v[0]-1/np.sqrt(T))<1e-12
        untagged[s]=v[0]
    def decode(s):
        A=[branch_word(s,block) for block in blocks[:3]]
        assert set(A)<={1,2}
        x=sum((val==2)<<j for j,val in enumerate(A))
        y=branch_word(s,blocks[-1])
        assert y.bit_count()%2==1
        return x,y
    ys=sorted(set(decode(s)[1] for s in stops))
    assert len(ys)==(5 if num==1 else 16)
    vec=np.zeros((8,len(ys)))
    for s,v in untagged.items():
        x,y=decode(s)
        z=(y&7)^(7 if y&8 else 0)
        vec[x,ys.index(y)]=v*(-1)**((x&z).bit_count())
    assert np.allclose(vec**2,1/T)
    # 对真实线串直接做偏迹，并按实际物理线的汉明距离乘入独立翻相因子。
    prob=[]
    for side,strings,block in [('甲',list(range(8)),vec),('乙',ys,vec.T)]:
        A=block@block.T;B=np.diag(A.diagonal())
        assert np.allclose(B,np.eye(len(B))/len(B))
        print(side,'无噪声时非零本征值',np.round(np.linalg.eigvalsh(A)[-min(vec.shape):],9))
        for p in (0,.05,.1,.2,.4,.5):
            step=4 if side=='甲' else 2
            mult=np.array([[(1-2*p)**(step*(x^y).bit_count()) for x in strings] for y in strings])
            P=.5+abs(np.linalg.eigvalsh(A*mult-B)).sum()/4
            if not p:
                assert abs(P-{(1,'甲'):.6875,(1,'乙'):.5,(5,'甲'):.5,(5,'乙'):.75}[num,side])<1e-12
            if (num,side) in [(1,'乙'),(5,'甲')]:
                assert abs(P-.5)<1e-12
            elif num==5:
                assert abs(P-(.5+(1-2*p)**8/4))<1e-12
            else:
                # 由 3 个逻辑位的 X 读数，独立核对噪声后最优率。
                q=(1-(1-2*p)**4)/2
                L=[0,1,2,4,7]
                vals=[sum(q**((w^h).bit_count())*(1-q)**(3-(w^h).bit_count()) for h in L)/5 for w in range(8)]
                assert abs(P-(.5+sum(abs(v-1/8) for v in vals)/4))<1e-12
                t=(1-2*p)**4
                assert abs(P-(.5+(6*t+6*t**3+3*t*max(0,t+t*t-1))/80))<1e-12
            prob.append((side,p,P))
        print(side,'翻相率和判别率',[(p,round(float(P),11)) for g0,p,P in prob if g0==side])
    # 对照每根出线一律等概率。它不满足五灯的终局均匀性。
    if num==5:
        _,uniform,_=g.expand()
        assert len({p for k,p in uniform.values()})==3
        print('若乙始终等概率选支路，三类终局概率为',sorted(str(p*8) for p in {p for k,p in uniform.values()}))
    return g,blocks

def stationary(g):
    # 完全不走路。直接在 F₂ 上解每个点的停机约束，连同唯一出口一起解。
    m=len(g.wire)+1
    rows=[(mask,(g.lamps>>i)&1) for i,mask in enumerate(g.touch)]
    pivots=[]
    for j in range(m):
        sel=next((t for t in range(len(pivots),len(rows)) if rows[t][0]>>j&1),None)
        if sel is None:continue
        i=len(pivots);pivots.append(j)
        rows[i],rows[sel]=rows[sel],rows[i]
        x,b=rows[i]
        for k,(y,c) in enumerate(rows):
            if k!=i and y>>j&1:rows[k]=(x^y,b^c)
    assert len(pivots)==g.n
    free=sorted(set(range(m))-set(pivots))
    values=set()
    for opts in product((0,1),repeat=len(free)):
        u=sum(v<<j for j,v in zip(free,opts))
        for j,(w,c) in zip(pivots,rows):
            u|=(((u&w).bit_count()^c)&1)<<j
        assert g.lit(u)==[]
        values.add(u)
    assert len(values)==2**(m-g.n)
    return values

def static_contrast():
    records=[]
    for n in [1,5]:
        g,b,w=serial((2,2,2,5),4,n-1)
        full=stationary(g);actual=g.all_stops()
        assert actual<=full and len(full)==128 and len(actual)==(40 if n==1 else 128)
        assert len({tuple(s>>i&1 for i in w+[g.exit]) for s in full})==1
        assert set().union(*(set(k for k in range(g.exit) if s>>k&1) for s in actual))>=set(range(12))
        used=set()
        for s,edges,_ in g.enumerate():used.update(edges)
        assert used==set(range(g.exit+1))
        for title,Z in [('实际',actual),('静态',full)]:
            table={}
            for s in Z:
                a=[branch_word(s,block) for block in b[:3]]
                assert set(a)<={1,2}
                x=sum((z==2)<<j for j,z in enumerate(a))
                y=branch_word(s,b[-1])
                z=(y&7)^(7 if y&8 else 0)
                assert (x,y) not in table
                table[x,y]=(-1)**((x&z).bit_count())
            ys=sorted(set(y for x,y in table))
            M=np.array([[table[x,y] for y in ys] for x in range(8)],dtype=np.int64)
            rank=min(M.shape)
            G=M.T@M if len(ys)<8 else M@M.T
            assert np.array_equal(G,max(M.shape)*np.eye(rank,dtype=np.int64))
            pair=[1-Q(rank,2*dim) for dim in M.shape]
            assert pair==([Q(11,16),Q(1,2)] if len(ys)==5 else [Q(1,2),Q(3,4)])
            print(n,'灯',title,'表数',len(Z),'与实际走法之差',len(Z-actual),'甲乙最优率',*map(str,pair))
            records.append(table)
    assert records[1]==records[2]==records[3]
    assert all(records[1][z]==v for z,v in records[0].items())
    print('计算基概率只在本轮两来源之间固定。静态与可达的权重分别在各自表集上均匀。')

def difference():
    # 不对相位作任何假设时，判别所有可能成对差。逐个测试两区所有物理子集。
    for m in (1,5):
        g,blocks,connector=serial((2,2,2,5),4,m-1)
        reach=g.all_stops()
        def flag(s):
            x=[s>>block[1][0]&1 for block in blocks[:3]]
            y=[s>>k&1 for k,_ in blocks[3]]
            return (-1)**(sum(a*(y[i]^y[3]) for i,a in enumerate(x)))
        signs={s:flag(s) for s in reach}
        for region,wholes in [('甲',blocks[:3]),('乙',blocks[3:])]:
            wire=sum(1<<j for b in wholes for path in b for j in path)
            mask=wire; minimum=100;count=0;tot=0
            while True:
                groups=defaultdict(list)
                for z in reach:groups[z&~mask].append(z&mask)
                pairs=Counter()
                for h,U in groups.items():
                    for i,u in enumerate(U):
                        for v in U[i+1:]:
                            pairs[min(u,v),max(u,v)]+=signs[h|u]*signs[h|v]
                tot+=1
                if any(pairs.values()):
                    minimum=min(minimum,mask.bit_count())
                    count+=1
                if not mask:break
                mask=(mask-1)&wire
            print('初灯',m,region,'区域子集',tot,'可辨子集',count,'最少线数',minimum if count else '无')
            assert (count,minimum)=={(1,'甲'):(4096-15**3,4),(1,'乙'):(0,100),(5,'甲'):(0,100),(5,'乙'):(4,8)}[m,region]

if __name__=='__main__':
    static_contrast()
    probabilities()
    check(1)
    check(5)
    difference()
    print('OK')