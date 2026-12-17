"""两份和三份的严格门槛。全程有理数运算，不依赖任何数值线性代数包。"""
from fractions import Fraction as F
if not __debug__:raise RuntimeError('请勿启用 -O')

def bound(x,places=13):
    unit=10**places
    i=x*unit//1
    return f'{i//unit}.{i%unit:0{places}d}'

def check(p):
    x=3*(1-2*p)**4
    # l 为 49 倍差矩阵的特征值。第四个根为 -x²。
    def poly(l):
        return l**3-l*l*x*x-l*x**4-50*l*x*x+x**6-48*x**4
    gap=F(65,1000)
    assert x*x>49*gap
    assert poly(-50)<0<poly(-6) and poly(-49*gap)<0
    lo=F(0);hi=F(49)
    assert poly(lo)<0<poly(hi)
    for _ in range(100):
        mid=(lo+hi)/2
        if poly(mid)<=0:lo=mid
        else:hi=mid
    assert poly(lo)<=0<poly(hi)
    # 正方向为 (u,1,1,w)，消去正根后分子分母全为正数。
    assert lo>x*x
    u0=(8*x*lo+6*x**3)/(hi**2-x**4)
    u1=(8*x*hi+6*x**3)/(lo**2-x**4)
    w0=(6*x*lo+8*x**3)/(hi**2-x**4)
    w1=(6*x*hi+8*x**3)/(lo**2-x**4)
    assert 0<u0<u1 and 0<w0<w1 and u1*w1<1
    detmin=(1-u1*w1)**2/(u1**2+2+w1**2)**2
    assert detmin>F(3,100000)
    # 使用统一较弱的有理下界，方便手算复核。
    loss=gap*F(3,100000)/2
    p1=F(1,2)+x/14
    joint0=F(1,2)+lo/98
    joint1=F(1,2)+hi/98
    sep2=joint1-loss
    b=F(1,2)+x/7
    three=F(1,4)+(3*b*b-2*b**3)/2
    assert p1<F(2,3) and sep2<F(2,3)<joint0 and three>F(2,3)
    print('p =',p)
    print('单份最优率',bound(p1),'两份联合最优率',bound(joint0),bound(joint1))
    print('归一化正本征向量的系数阵行列式平方下界',bound(detmin))
    print('可分测量两份上界',bound(sep2),'逐份测三份下界',bound(three))
    print('门槛不等式以有理数直接比较，上述小数只作截尾显示。')
def same_p():
    p=F(6,100)
    t=(1-2*p)**4
    q=F(6,7)
    a1=F(1,2)+q*t/4
    a2=F(1,2)+2*q*(1-q)*t/4+q**2*(t/4+t*t/8)
    x=3*t
    def poly(l):return l**3-l*l*x*x-l*x**4-50*l*x*x+x**6-48*x**4
    assert poly(F(49,3))>0 and poly(F(0))<0
    lo=F(0);hi=F(49,3)
    for _ in range(100):
        mid=(lo+hi)/2
        if poly(mid)<=0:lo=mid
        else:hi=mid
    assert poly(lo)<=0<poly(hi)
    b=F(1,2)+x/7
    b3=F(1,4)+(3*b*b-2*b**3)/2
    assert a1<F(2,3)<a2 and b3>F(2,3)
    print('p = 6%，单份',bound(a1),'甲两份',bound(a2),'乙两份',bound(F(1,2)+hi/98),'乙三份下界',bound(b3))
    print('乙网三次因子在 49/3 的值',poly(F(49,3)))
if __name__=='__main__':
    same_p()
    check(F('0.0576220'))
    check(F('0.0576223'))
    print('OK')
