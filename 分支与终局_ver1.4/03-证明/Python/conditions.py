"""附录 E、G 的两个边界例。全程使用有理数，断言与公式并列。
一、把三条两段支路的四种静态解真正投影到前两条，按隐藏位分组。
二、同一对信道，分开计算给定操作序列与保留环境记录的选择。
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import channels

def reduced_blocks():
    # 单负入口且出口为负。三条支路各自同号，负支路数为奇。
    rows=[(a,a,b,b,c,c,1) for a,b,c in product((0,1),repeat=3) if a^b^c]
    assert len(rows)==4
    byhidden=defaultdict(list)
    for row in rows: byhidden[row[4:]].append(row[:4])
    R=len(set(r[:4] for r in rows))
    assert R==4 and sorted(map(len,byhidden.values()))==[2,2]
    for p in [F(0),F(1,10),F(1,2),F(3,4),F(1)]:
        D=F(0)
        for block in byhidden.values():
            u,v=block
            val=F(0)
            # 先算每个误差掩码在两串上留下的相对符号，再依概率求平均。
            for m in product((0,1),repeat=4):
                weight=p**sum(m)*(1-p)**(4-sum(m))
                sign=(-1)**sum((i^j)*k for i,j,k in zip(u,v,m))
                val+=weight*sign/F(len(rows))
            assert val==(1-2*p)**4/R
            D+=abs(val)   # 本块特征值为 ±val，迹距离贡献 abs(val)
        assert D==abs(1-2*p)**4/2
        print('R',R,'p',p,'块的非对角元',val,'迹距离',D,'等先验最优猜对率',(1+D)/2)

def prepare(choice):
    # choice=1 保存 a，choice=2 保存 b。把保留的坐标等概率重制为 a,b。
    def entry(row,col): return tuple(tuple(int(i==row and j==col) for j in range(3)) for i in range(3))
    return ((1,entry(0,0)),(1,entry(0,3-choice)),(F(1,2),entry(1,choice)),(F(1,2),entry(2,choice)))

def controls():
    acts=tuple(map(prepare,(1,2)))
    assert channels.decide(acts)==(True,2,())
    exact=[channels.bound(acts,n) for n in range(1,9)]
    assert exact==[F(1,2**(n-1)) for n in range(1,9)]
    print('不读制备记录，长度 1 至 8 的统一上界',*exact)
    # 另按三种基输入递推，不假设保留率已知。
    for n in range(1,9):
        for word in product((1,2),repeat=n):
            for start in range(3):
                s=tuple(F(i==start) for i in range(3))
                for act in word:
                    r=s[act]
                    s=(1-r,r/2,r/2)
                assert 1-s[0]==(exact[n-1] if start==word[0] else 0)
    # 从 a 开始。根据实际读到的制备标签为每条历史选择动作。
    masses=(F(0),F(1),F(0))
    for _ in range(32):
        out=[F(0),F(0),F(0)]
        for tag,weight in enumerate(masses):
            choice=2 if tag==2 else 1
            if choice==tag:
                out[1]+=weight/2
                out[2]+=weight/2
            else: out[0]+=weight
        masses=tuple(out)
        assert masses==(F(0),F(1,2),F(1,2))
    print('读取重制记录后选操作，前 32 步每一步的 (g,a,b) 均为 0,1/2,1/2。')

if __name__=='__main__':
    reduced_blocks()
    controls()
