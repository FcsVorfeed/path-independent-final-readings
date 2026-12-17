"""正文十一图。纯矢量，坐标由接线、噪声式和指定掩码样本生成。"""
from pathlib import Path
from math import pi,sin
from random import Random
from xml.sax.saxutils import escape
out=Path(__file__).resolve().parent
ink='#122e41';muted='#486471';line='#d7e3e5';faint='#f4f8f8'
teal='#006b64';green='#e2f3ef';orange='#b3481f';peach='#fcece3';navy='#245477'
gold='#e8a039';gray='#9cadb6';sky='#e5eef8'
def reset():r.clear()
def rect(x,y,w,h,c,rx=0):r.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{c}"/>')
def path(d,c,w=2,dash='none'):
    r.append(f'<path d="{d}" stroke="{c}" fill="none" stroke-width="{w}" stroke-linecap="round" stroke-linejoin="round" stroke-dasharray="{dash}"/>')
def ln(x,y,x1,y1,c,w=2,dash='none'):path(f'M{x},{y} L{x1},{y1}',c,w,dash)
def dot(x,y,rad,c='white',edge=ink,w=2):
    r.append(f'<circle cx="{x}" cy="{y}" r="{rad}" fill="{c}" stroke="{edge}" stroke-width="{w}"/>')
def text(x,y,t,sz=15,c=ink,b=500,a='middle',font='Microsoft YaHei, PingFang SC, sans-serif'):
    r.append(f'<text x="{x}" y="{y}" text-anchor="{a}" fill="{c}" font-size="{sz}" font-weight="{b}" font-family="{font}">{escape(t)}</text>')
def save(title,h,desc):
    (out/(title+'.svg')).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" role="img" viewBox="0 0 720 {h}" width="720" height="{h}"><title>{escape(desc)}</title>'+''.join(r)+'</svg>\n','utf8')
    reset()
r=[]
rect(0,0,720,202,faint,9);rect(8,8,273,146,green,7);rect(440,8,271,146,peach,7)
text(141,32,'甲区  ·  12 根',16,teal,700);text(365,32,'确定线  ·  4 根',14,muted,600)
text(573,30,'乙区  ·  10 根',16,orange,700)
cy=92
for j in range(3):
    x=32+75*j
    path(f'M{x},{cy} l37.5,-31 l37.5,31 l-37.5,31 Z',teal,2.8)
    dot(x+37.5,cy-31,4.2,'white',teal);dot(x+37.5,cy+31,4.2,'white',teal)
    text(x+37.5,cy+5,'x'+str(j+1),14,teal,700)
ln(257,cy,463,cy,muted,2.4)
for i in range(5):
    x=562;y=cy+(i-2)*23
    path(f'M463,{cy} L{x},{y} L660,{cy}',orange,2.6)
    dot(x,y,4.1,'white',orange,2)
ln(660,cy,698,cy,ink,2.4)
path('M690,87 L698,92 L690,97',ink,2.6)
text(662,77,'D',14,ink,700)
text(686,120,'出口',13,muted)
for i in range(4):dot(32+75*i,cy,5.6,'white',teal)
def lamp(x,y,extra):
    if extra:dot(x,y,10.7,'white',orange,1.8)
    dot(x,y,6.6,gold,ink,1.8)
lamp(32,cy,False)
for i in range(1,5):lamp(257+51.5*i,cy,True)
lamp(72,179,False);text(89,184,'两轮都亮',14,ink,600,'start')
lamp(252,179,True);text(271,184,'第二轮添亮',14,ink,600,'start')
dot(440,179,4.4,'white',muted);text(455,184,'其余点初暗    ·    从左向右走',14,muted,500,'start')
save('两区接线',202,'三个菱形、四根确定线和五条两步支路。第一轮只亮最左端，第二轮在四个确定线右端补灯。')

rect(0,0,720,165,faint,9)
text(11,26,'乙区搭档示例',15,ink,700,'start')
for j in range(5):
    x=240+79*j
    text(x,26,'支路 '+str(j+1),13,muted,550)
    for k in range(2):
        y=53+37*k
        b=([1,0,0,0,0] if k==0 else [0,1,1,1,0])[j]
        rect(x-32,y-14,64,28,teal if b else 'white',5)
        text(x,y+6,'−   −' if b else '+   +',17,'white' if b else muted,650)
    ln(x-28,118,x+28,118,orange if j<4 else gray,2.5)
    text(x,142,'翻两根' if j<4 else '不变',14,orange if j<4 else muted,600)
text(20,59,'10000',17,teal,700,'start');text(20,96,'01110',17,teal,700,'start')
text(111,59,'z = 100',15,ink,600,'start');text(111,96,'z = 100',15,ink,600,'start')
text(655,73,'同相',16,teal,700);text(655,140,'共 8 根',15,orange,700)
text(18,142,'每格代表两根线',14,muted,500,'start')
save('八线翻转',165,'一负表和三负表给出同一个相位标签，两者在第一至第四支路上相反。')

def trace(f,x0,x1,y0,H,low,high,c,steps=370,dash='none',w=3):
    d=' '.join(('M' if i==0 else 'L')+f'{x0+(x1-x0)*i/steps:.3f},{y0-H*(f(i/steps)-low)/(high-low):.3f}' for i in range(steps+1))
    path(d,c,w,dash)
def ax(y0,h,lo,hi,ticks,x0,x1):
    for y in ticks:
        z=y0-h*(y-lo)/(hi-lo)
        ln(x0,z,x1,z,line,1.3)
        text(x0-9,z+4.5,f'{y*100:.0f}%',13,muted,500,'end')
    ln(x0,y0,x1,y0,gray,1.3)
def pa(p):
    t=(1-2*p)**4
    return .5+(6*t+6*t**3+3*t*max(0,t+t*t-1))/80
def pb(p):return .5+(1-2*p)**8/4
rect(0,0,720,184,faint,9)
x0,x1,y0,H=56,685,152,119
ax(y0,H,.5,.75,[.50,.55,.6,.65,.7,.75],x0,x1)
for i in range(6):
    x=x0+i*(x1-x0)/5
    text(x,y0+20,f'{i*5}%',13,muted)
for j,(c,name) in enumerate(((teal,'一灯看甲'),(orange,'五灯看乙'))):
    x=77+j*129
    ln(x,15,x+22,15,c,3.1,'none' if j==0 else '7 4')
    text(x+30,20,name,14,c,650,'start')
text(685,20,'横轴为单线翻相概率',13,muted,500,'end')
for f,c,d in [(pb,orange,'7 4'),(pa,teal,'none')]:trace(lambda z:f(.25*z),x0,x1,y0,H,.5,.75,c,dash=d)
for i,p in enumerate(((1-((5**.5-1)/2)**.25)/2,(1-3**(-.25))/2)):
    x=x0+p/.25*(x1-x0);y=y0-H*(pa(p)-.5)/.25
    ln(x,y-3,x,70+i*12,muted,1.4,'3 3')
    dot(x,y,4.2,'white',ink,2)
    text(x,61+i*12,('判决改变  ' if not i else '胜率相等  ')+f'{100*p:.2f}%',14,ink,650)
save('噪声曲线',184,'独立翻相率提高时，五灯乙区的成功率比一灯甲区下降得更快。')

rect(0,0,720,178,faint,9)
x0=133;x1=686
def ax0(r):return x0+(x1-x0)*(r-.6284)/(.6316-.6284)
for i,(a,name) in enumerate(((.6290534432062,'5 张可达表'),(.6310955293040,'16 张奇表'))):
    z=ax0(a);y=49+58*i
    rect(x0,y-13,z-x0,26,sky,2);rect(z,y-13,x1-z,26,peach,2)
    text(15,y+6,name,15,ink,650,'start')
    text((x0+z)/2,y+5,'趋于 50%',14,navy,650)
    text((z+x1)/2,y+5,'趋于 100%',14,orange,650)
    ln(z,y-15,z,y+15,ink,2.3);text(z,y-21,f'{100*a:.4f}%',14,ink,700)
x=ax0(.63)
ln(x,19,x,130,teal,2.2,'4 4')
text(x,14,'取 63%',14,teal,700)
for a in (.6285,.629,.6295,.63,.6305,.631,.6315):
    x=ax0(a);ln(x,131,x,135,gray,1)
    text(x,149,f'{100*a:g}%',12,muted)
text(407,170,'每线可见率    ·    单线翻相率固定为 10%    ·    纵向比较同一参数',13,muted)
save('两个门槛',178,'63% 介于两个根之间，五种可达表时落在高判别率一侧，静态奇表时却在低判别率一侧。')

rect(0,0,720,246,faint,9)
rnd=Random(77)
seed=[rnd.randrange(20) for _ in range(4000)]
for j,t in enumerate((9,11)):
    y0=45+j*89
    modes=[]
    for i in range(1000):
        k=sum(x<t for x in seed[4*i:4*i+4])
        x=106+6.0*(i%100);y=y0+6.7*(i//100)
        c=teal if k==4 else orange if not k else '#d5e0e4'
        modes.append(k)
        rect(x,y,5.2,5.8,c,.65)
    text(53,y0+25,str(5*t)+'%',22,ink,700)
    text(53,y0+49,'k = '+str(j*48),15,teal,650)
    text(106,y0-7,'完整 '+str(modes.count(4))+'　　隐藏 '+str(modes.count(0))+'　　部分 '+str(1000-modes.count(4)-modes.count(0)),14,ink,550,'start')
    text(704,y0-7,'误判率 '+('1 / 2' if not j else '1 / 2⁴⁹'),14,ink,600,'end')
ln(22,211,698,211,line,1)
for x,c,s in [(20,teal,'完整可见'),(129,orange,'完全隐藏'),(238,'#d5e0e4','部分可见')]:
    rect(x,221,12,12,c,1)
    text(x+19,232,s,14,ink,550,'start')
text(700,232,'每格一段，按行排列    ·    一次固定示例',13,muted,500,'end')
save('千段观测',246,'同一批 4000 个抽数，可见率从四成五升到五成五，示例中的独立校验数从 0 变成 48。')

rect(0,0,720,215,faint,9)
x0,x1,y0,H=64,680,179,132
ax(y0,H,0,1,[0,.25,.5,.75,1],x0,x1)
for i,s in enumerate(['0','π/2','π','3π/2','2π']):
    text(x0+(x1-x0)*i/4,200,s,15,muted)
for j,(c,name) in enumerate(((navy,'每次用新位置'),(orange,'只用一位循环记忆'))):
    x=79+173*j
    ln(x,20,x+22,20,c,3.1,'6 4' if j==0 else 'none')
    text(x+30,25,name,14,c,650,'start')
text(686,25,'右支最后为零的概率',14,ink,500,'end')
trace(lambda x:.5*(1+sin(2*pi*x)),x0,x1,y0,H,0,1,orange,w=3.3)
ln(x0,y0-H/2,x1,y0-H/2,navy,2.8,'6 4')
for i in (1,3):
    x=x0+(x1-x0)*i/4;y=y0-H if i==1 else y0
    ln(x,y,x,y0-H/2,muted,1.2,'3 4')
    for z,c in ((y,orange),(y0-H/2,navy)):dot(x,z,4.1,'white',c,2.4)
text(635,200,'插入相位',14,muted,500,'end')
save('途中相位',215,'每次用新位置时为 50%，只用一位循环记忆时，随插入相位按正弦函数变化。')



# 共用一个末段的接线。符号数由上方标注说明，省略的菱形只用虚线连接。
rect(0,0,720,191,faint,9)
rect(9,8,388,143,green,7);rect(406,8,305,143,peach,7)
text(202,32,'甲区  ·  4d 个菱形',16,teal,700)
text(556,32,'乙区  ·  共用 d 条末支路',16,orange,700)
Y=95
for x in [35,111,245,321]:
    path(f'M{x},{Y} l38,-31 l38,31 l-38,31 Z',teal,2.7)
    for y in [Y-31,Y+31]:dot(x+38,y,4.4,'white',teal)
ln(187,Y,245,Y,teal,2.5,'4 7')
for i in [-2,-1,1,2]:
    y=Y+22*i
    path(f'M397,{Y} L534,{y} L653,{Y}',orange,2.5)
    dot(534,y,4.3,'white',orange)
for y in [90,95,100]:dot(534,y,1.25,orange,orange,.5)
for x in [111,187,245,321,397]:dot(x,Y,5,'white',teal)
lamp(35,Y,False);dot(653,Y,5,'white',orange)
ln(653,Y,696,Y,ink,2.7);path('M688,90L696,95L688,100',ink,2.3)
text(665,80,'D',14,ink,700)
text(77,176,'起点只亮一盏',14,ink,600)
text(305,176,'每个菱形独立二选一',14,teal,650)
text(568,176,'最后只走一条支路',14,orange,650)
save('共同末段',191,'只点一盏灯，经过四倍于末段支路数的菱形，最后仅选一条支路。')

# 两条静态曲线。横轴只画 0.4 到 0.7，方便读出临界值。
rect(0,0,720,220,faint,8)
x0=81;x1=682;y0=174;yt=58
def xx(a):return x0+(x1-x0)*(a-.4)/.3
def yy(p):return y0-(y0-yt)*(p-.5)*2
for a in [.4,.45,.5,.55,.6,.65,.7]:
    x=xx(a);ln(x,y0,x,yt,line,1)
    text(x,y0+23,str(round(a*100))+'%',14,muted,600)
for y,L in [(yt,'100%'),(yy(.75),'75%'),(y0,'50%')]:
    ln(x0,y,x1,y,line,1.6);text(x0-11,y+5,L,14,muted,550,'end')
def jump(a,p,c,dx,st):
    x=xx(a);y=yy(p)
    ln(x0,y0+dx,x,y0+dx,c,2.8,st)
    ln(x,yt+dx,x1,yt+dx,c,2.8,st)
    ln(x,y0,x,yt,c,1.1,'4 6')
    for b in [yt,y0]:dot(x,b+dx,4,'white',c,2)
    dot(x,y,5.6,c,'white',1)
jump(.5,.860177875991997,navy,-2.6,'6 5')
jump(.591128176639175,.75,orange,2.6,'none')
text(xx(.5)+11,yy(.86018)+5,'86.02%',14,navy,650,'start')
text(xx(.591128)+11,yy(.75)+5,'75%',14,orange,650,'start')
text(xx(.591128)-12,y0-9,'59.11%',13.5,orange,700,'end')
ln(x0,yt,x1,yt,teal,2.7,'2 6')
ln(34,24,58,24,teal,3,'2 6');text(66,29,'实际可达，两种噪声',14,teal,650,'start')
ln(247,24,271,24,navy,3,'6 5');text(279,29,'静态，无噪声',14,navy,650,'start')
ln(426,24,450,24,orange,3);text(458,29,'静态，翻相率 10%',14,orange,650,'start')
text(675,215,'每根线的可见率',12,muted,500,'end')
save('末段分界',220,'可达模型在图示区间均趋于百分之百。静态两条曲线在临界点的极限分别为约百分之八十六和百分之七十五。水平重合线轻微错开，仅为便于阅读。')

# 两区各 56 根。把 3r−2 个 CZ 的精确位置逐格画出。
rect(0,0,720,221,faint,8)
r0=14
for i in (0,1,15):
    k={0:1,1:14,15:13}[i]
    color,title={0:(muted,'0'),1:(teal,'14 列  ·  各连一个菱形'),15:(orange,'13 列  ·  各连相邻两个菱形')}[i]
    text(91+22*(i+(k-1)/2),21,title,14,color,650)
    rect(81+22*i,31,k*22-2,154,('#e3e9ec' if i==0 else green if i==1 else peach),4)
for i in range(r0):
    if i in (0,4,9,13):text(70,40.5+11*i,str(i+1),12,muted,600,'end')
    for j in range(2*r0):
        bit=j==i+1 or (j>=15 and j-15<=i<=j-14)
        c=(teal if j<15 else orange) if bit else '#c3d2d5'
        dot(91+22*j,36.5+11*i,4.2 if bit else 1.2,c,c,.5)
text(15,75,'菱',14,ink,550,'start');text(15,94,'形',14,ink,550,'start');text(15,113,'编',14,ink,550,'start');text(15,132,'号',14,ink,550,'start')
text(335,208,'每列代表一条末段支路，深色圆点代表一个受控翻相门',14,muted,550)
text(676,208,'共 40 个',14,ink,700,'end')
save('四十门',221,'十四个菱形和二十八条末支路之间的所有四十个门。第一列不加门。')

# 同一批线的联合极限。U 为横轴，V 为纵轴，着色区恰为异号的两个 45 度扇形。
from math import cos
rect(0,0,720,227,faint,8)
cx,cy,r0=145,114,90
def wedge(a,b,c):
    x,y=cx+r0*cos(a),cy-r0*sin(a)
    u,v=cx+r0*cos(b),cy-r0*sin(b)
    r.append(f'<path d="M{cx},{cy} L{x},{y} A{r0},{r0} 0 0,0 {u},{v} Z" fill="{c}"/>')
wedge(-pi/4,pi/2,'#dce7ee');wedge(pi/2,3*pi/4,peach)
wedge(3*pi/4,3*pi/2,'#e4ebee');wedge(3*pi/2,7*pi/4,green)
ln(cx,14,cx,211,ink,1.55)
ln(cx-r0-12,cy,cx+r0+13,cy,muted,1.2,'5 4')
ln(cx-72,cy-72,cx+72,cy+72,ink,1.8)
text(cx+9,17,'V',14,ink,700,'start')
text(cx+r0+18,cy+5,'U',14,ink,700,'start')
text(72,36,'U+V = 0',13,ink,600)
text(119,57,'⅛',21,orange,700);text(170,185,'⅛',21,teal,700)
text(187,87,'⅜',23,ink,650);text(98,160,'⅜',23,ink,650)
text(542,31,'静态模型的最优率',15,muted,600)
text(466,57,'低',15,ink,600);text(619,57,'高',15,ink,600)
for i,t in enumerate(('低','高')):
    text(377,99+64*i,t,15,ink,600)
    for j in range(2):
        c=(orange if i==0 else teal) if i!=j else ink
        rect(395+154*j,68+64*i,145,54,(peach if i==0 else green) if i!=j else '#e0eaef',5)
        text(467+154*j,102+64*i,'12.5%' if i!=j else '37.5%',20,c,700)
text(320,120,'实际',15,muted,600);text(320,143,'模型',15,muted,600)
text(540,215,'两块彩色区域合计占 25%',14,ink,600)
save('同一批线',227,'两种判断相反时，标准正态极限落在夹角四十五度的两个扇形之一。')

# 同一个 4d 菱形加 d 末段的系统，任意相位下的两道门槛。只展示局部横轴。
from math import log2
rect(0,0,720,215,faint,8)
def cap(w):
    q=(1-.8**w)/2
    return 1+q*log2(q)+(1-q)*log2(1-q)
u=1/(1+cap(4)**.25)
l0,h0=.62,.64
for _ in range(60):
    y=(l0+h0)/2
    if 4*(y**4*cap(4)-(1-y)**4)+y*y*cap(2)-(1-y)**2>0:h0=y
    else:l0=y
s0=(l0+h0)/2
X=lambda a:70+604*(a-.62)/.02
rect(X(u),38,X(s0)-X(u),129,'#fbe7c2',3)
for x in [.62,.625,.63,.635,.64]:
    xx0=X(x)
    ln(xx0,43,xx0,169,muted if x==.63 else line,1,'3 5' if x==.63 else 'none')
    text(xx0,194,f'{100*x:g}%',14,ink if x==.63 else muted,650)
for y,t in ((49,'100%'),(106,'75%'),(163,'50%')):
    ln(70,y,674,y,line,1.5);text(61,y+5,t,14,muted,550,'end')
for x,k,c,dash in [(X(u),-2,teal,'none'),(X(s0),2,orange,'7 4')]:
    ln(70,163+k,x,163+k,c,3,dash)
    ln(x,49+k,674,49+k,c,3,dash)
    ln(x,49,x,163,c,1.4,'2 4')
    for y in (49,163):dot(x,y+k,4.3,'white',c,2)
    dot(x,106,5,c,c,1)
text(X(u)-13,111,'62.7276%',15,teal,700,'end')
text(X(s0)+13,111,'63.2593%',15,orange,700,'start')
ln(70,20,94,20,teal,3);text(106,25,'真实可达',14,teal,650,'start')
ln(208,20,232,20,orange,3,'7 4');text(244,25,'全部静态',14,orange,650,'start')
text(674,25,'翻相率 10%  ·  大规模极限',14,ink,600,'end')
text(676,212,'单线可见率',12,muted,500,'end')
save('门槛错位',215,'任意逐表相位下，真实与静态的平均最优率的最小值先后从一半升至一。金色带内极限相反。重合部分略微错开。')

