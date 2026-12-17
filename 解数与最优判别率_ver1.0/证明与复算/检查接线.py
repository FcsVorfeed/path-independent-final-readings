"""不访问外部依赖的结构检验。直接按实际选边图作圈秩判定。"""
from 接线 import Net,rank,lt,share,formula_value,open_cnf,calibrate,expected
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from collections import Counter
from random import Random
if not __debug__:raise RuntimeError('必须保留断言')

def assign(n):
    return product((0,1),repeat=n)

def brute(n,cnf):
    return sum(all(any(b[abs(i)-1]==(i>0) for i in row) for row in cnf) for b in assign(n))

def test_open():
    cases=[(1,[]),(1,[(1,)]),(1,[(1,),(-1,)]),(1,[()]),(1,[(1,-1)]),(2,[(1,2)]),(2,[(-1,2)])]
    cnt=0
    for n,cs in cases:
        g,s,t,l=open_cnf(n,cs)
        hits=0
        for bit in assign(len(g.pairs)):
            es=g.edges(bit)
            assert rank(es)==0
            hits+=rank(es+[(s,t)]);cnt+=1
        assert Q(hits,2**len(g.pairs))==Q(brute(n,cs),2**l)
    print('开口公式',len(cases),'组选边总次数',cnt)
    cnt=0
    for w in range(1,8):
        for a in range(1+(1<<w)):
            g=Net();t=g.vertex();s=lt(g,a,w,t)
            hits=0
            for j,b in enumerate(assign(w)):
                es=g.edges(tuple(reversed(b)))
                assert rank(es)==0 and rank(es+[(s,t)])==(j<a)
                hits+=j<a;cnt+=1
            assert hits==a
    print('比较器检查次数',cnt)

def threshold():
    cases=[(1,[]),(1,[(1,)]),(1,[(1,),(-1,)]),(2,[])]
    ts=list(map(lambda x:Q(*x),[(5,8),(2,3),(3,4),(7,8),(9,10),(13,25),(501,1000),(63,64)]))
    c=Counter()
    for n,cnf in cases:
        k=brute(n,cnf)
        for T in range(2**n+1):
            for tau in ts:
                g,pr=calibrate(n,cnf,T,tau)
                assert g.ctr==list(range(len(g.pairs)))
                g.four()
                P=expected(k,pr)
                assert (P>tau)==(k>T) and (P==tau)==(k==T and tau.denominator.bit_count()==1)
                c['参数']+=1
                # 大图另作分段核对，以下整图验证不调用解析计数。
                if len(g.pairs)>16:continue
                ranks=Counter(rank(g.edges(b)) for b in assign(len(g.pairs)))
                actual=1-sum(Q(m,1<<j) for j,m in ranks.items())/2**(len(g.pairs)+1)
                assert actual==P,(g.pairs,ranks,T,actual,P)
                c['穷举整图']+=1;c['整图选边次数']+=sum(ranks.values())
                if n==1 and cnf==[(1,)] and T==1:
                    print('F=x，T=1，门槛',tau,'选边圈秩分布',dict(sorted(ranks.items())),'P',actual)
    print('完整门槛校验',dict(c))
    # 任意给定解数只用于事后验算，接线过程不接受该参数。
    ct=0
    for den in [*range(3,54),64,128,256]:
        for num in range(den//2+1,den):
            tau=Q(num,den)
            for T in range(5):
                g,pr=calibrate(2,[(1,2)],T,tau)
                for k in range(5):
                    P=expected(k,pr)
                    assert (P>tau)==(k>T)
                    assert (P==tau)==(k==T and tau.denominator.bit_count()==1)
                    ct+=1
    g,pr=calibrate(1,[],2,Q(513,1024))
    assert expected(2,pr)==Q(513,1024)
    # 大分母且 T 很小时也必须能取等，即使 floor(2^L u) 已经可以容纳 T。
    g,pr=calibrate(1,[(1,),(-1,)],0,Q(641,1024))
    assert expected(0,pr)==Q(641,1024)
    print('仅校验门槛代数，含非既约分母及假设解数',ct,'另测分母 1024 的取等')

def all_forms(n):
    rows={1:[1,2,('!',1),('!',2)]}
    for m in range(2,n+1):
        rows[m]=[(op,a,b) for j in range(1,m) for op in ('&','|') for a in rows[j] for b in rows[m-j]]
    return [expr for row in rows.values() for expr in row]

def shared():
    cnt=Counter()
    for e in all_forms(4):
        g=share(2,e)
        g.four()
        cnt['公式']+=1
        for b in assign(2):
            v=formula_value(e,b)
            for coin in (0,1):
                bits=g.sample(b+(coin,))
                es=g.edges(bits)
                assert rank(es)==v
                cnt['含闭边选边']+=1
    print('带符号叶的所有有序二叉公式，变量池 2，叶数 1–4',dict(cnt))
    e=('|',1,2)
    for h in (1,2,3,5,10):
        g=share(2,e,h)
        ranks=Counter(rank(g.edges(g.sample(z))) for z in assign(2+h))
        assert ranks=={0:2**h,h:3*2**h}
        print('x 或 y，共享份数',h,'P',1-sum(Q(m,1<<j) for j,m in ranks.items())/2**(3+h))
    rnd=Random(263)
    def rec(n,m):
        if m==1:return rnd.randint(1,n)
        if rnd.random()<.3:return ('!',rec(n,m-1))
        a=rnd.randrange(1,m)
        return (rnd.choice(('&','|')),rec(n,a),rec(n,m-a))
    ct=0
    for i in range(120):
        n=rnd.randint(1,6);expr=rec(n,rnd.randint(2,25));h=1+i%3
        g=share(n,expr,h)
        for z in assign(n+h):
            assert rank(g.edges(g.sample(z)))==h*formula_value(expr,z)
            ct+=1
    print('另有随机公式 120 个，seed=263，总选边次数',ct)
    # 重复和否定出现。若误把两个控制位独立，恒假式也会出现圈。
    g=share(1,('&',1,('!',1)))
    assert sum(rank(g.edges(g.sample(z))) for z in assign(2))==0
    assert sum(rank(g.edges(z)) for z in assign(3))==2
    print('阴性对照 x 与 非x，共享 0/4，错误地改成独立后 2/8')

if __name__=='__main__':
    test_open();threshold();shared()
    print('OK')

