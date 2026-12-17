"""不使用数态展开，直接在位置坐标上离散单位方差的热态核。数值交叉检查。"""
from pathlib import Path
from math import sqrt,pi
import numpy as np
if not __debug__:raise RuntimeError("请勿启用 -O")
def raw(m,h,n):
    r=3/(m+2)
    v=(1+r)/(2*(1-r))
    dx=20/n
    x=(np.arange(n)+.5)*dx-10
    plus=x[:,None]+x[None,:]
    minus=x[:,None]-x[None,:]
    H=(np.exp(-(plus-h)**2/8)-np.exp(-(plus+h)**2/8))*np.exp(-.5*v*v*minus**2)*dx/sqrt(2*pi)
    return .5+.25*np.abs(np.linalg.eigvalsh(H)).sum()
if __name__=='__main__':
    path=Path(__file__).resolve().parents[1]/'记录'/'联合常数.txt'
    lines=path.read_text(encoding='utf-8-sig').splitlines()
    rows=[s.split() for s in lines if len(s.split())==7 and s.split()[0].isdigit() and s.split()[4].isdigit()]
    assert len(rows)==11
    for m,c,*_ in rows:
        scores=[raw(int(m),sqrt(float(c)),n) for n in (192,352)]
        print('m',m,'192/352 点位置核',*scores)
        assert all(abs(s-2/3)<1e-10 for s in scores)
    print('OK')
