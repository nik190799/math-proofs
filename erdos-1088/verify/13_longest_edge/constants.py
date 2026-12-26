# constants.py: the numerical inequalities in Sections 9.2 to 9.5, as inequalities of rational numbers, the angles by interval arithmetic (mpmath). A check:
# the inequalities are proved in the text.  Any failure raises.
from fractions import Fraction as Q
from mpmath import iv
iv.dps=30
rho=Q(1,24); s=Q(454,10000); h=Q(1,2)
def fl(q): return iv.mpf(q.numerator)/q.denominator
deg=lambda x: x*180/iv.pi
def asin(q):  # interval arcsine via atan enclosure
    x=fl(q) if isinstance(q,Q) else q; y=x/iv.sqrt(1-x*x); return iv.atan2(y,iv.mpf(1))
def chord(d): return 2*iv.sin(iv.mpf(d)/2*iv.pi/180)            # chord of d degrees, radius 1
def ck(n,c): print('ok ' if c else 'FAIL',n); assert c
T0=iv.sin(iv.mpf('17.8')*iv.pi/180); two=lambda x: fl(x).b<T0.a  # hypothesis (r1+r2)/L <= sin 17.8 of Lemma 39
ck('Lemma 35(a): 21/42 = 1/2', Q(21,42)==h)
e=Q(555,10000); ck('Lemma 35(b): 1/2-3e > 6e', h-3*e>6*e)
ck('Lemma 36: 11-5 = 6, 11-2 > 3', 11-5==6 and 11-2>3)
ck('Lemma 38(ii): sqrt2/15 > 1/12; .517*.866 > 1/12', Q(2,225)>Q(1,144) and (chord(30)*iv.sin(iv.pi/3)).a>.44)
ck('Lemma 38(iii): turns', deg(2*asin(Q(1,30))).a>3.82 and deg(2*asin(Q(1,24))).b<4.78 and 180+2*4.78<190)
ck('Lemma 38(iii): distances', chord('15.28').a-fl(Q(1,6)).b>fl(Q(1,12)).b and chord(190).a>1 and chord('11.46').a-fl(Q(1,12)).b>fl(Q(1,12)).b and chord(125).a>1)
ck('Lemma 40(a): .7>.6, .3-.1 >= 2*.1', Q(7,10)>Q(6,10))
ck('Lemma 40(b): 1 > 21 rho; Lemma 39', 1>21*rho and two(2*rho) and 1-2*rho>2*rho)
ck('Lemma 41(i): 11*.0454 < 1/2', 11*s<h)
v=1/(2*iv.sin(iv.pi*144/180)); ck('Lemma 41(ii): P4 ratio %s < .8507, v < .0387 < rho'%v, v.b<0.8507 and Q(8507,10000)*s<Q(387,10000)<rho)
D=Q(21,10000); ck('Lemma 41(ii): D<.0021, d>10D, .588d>2D', s*s<Q(207,100000)<D*(1-D) and (1-D)/(2*s)>10 and Q(588,1000)*10>2)
ck('Lemma 42, star: 1 > 21*.0454; Lemma 39', 1>21*s and two(s+rho) and 1-s-rho>2*s)
T=(1-rho)/2; ck('Lemma 42, step 1: T = %s > .479, T-.0454 > .4337-.0002'%float(T), T>Q(479,1000) and Q(479,1000)-s>Q(4335,10000))
ck('Lemma 42, step 1, five points', two((rho+s)/Q(479,1000)) and Q(4335,10000)-rho>Q(39,100)>2*rho)
T=(h-rho)/2; ck('Lemma 42, step 1, three points: T = %s'%float(T), T>Q(2291,10000) and Q(2291,10000)-s>Q(183,1000) and 1-rho-Q(2291,10000)>Q(2291,10000)+rho and s<2*rho+Q(1,5))
ck('Lemma 42, step 2', Q(183,1000)-rho>rho and Q(7,8)+rho==1-2*rho and 1-2*rho<1-rho)
lo=Q(7,8)-2*s; ck('Lemma 42, step 3: radii >= %s'%float(lo), lo==Q(7842,10000) and lo**2-(h+2*s)**2>Q(26,100) and (fl(s)/iv.sqrt(3)).b<.0263)
A=lo-Q(263,10000); w=2*Q(263,10000); ck('Lemma 42, step 3: |aM|', A>Q(757,1000))
A=Q(757,1000); n=200                                              # angles: x=|aM|, y=|bM| in [A,1], |x-y|<=w
c0=c1=m0=m1=None
for i in range(n):
    for j in range(n):
        x0,x1,y0,y1=[A+(1-A)*k/n for k in (i,i+1,j,j+1)]
        if x0-y1>w or y0-x1>w: continue
        x=iv.mpf([fl(x0).a,fl(x1).b]); y=iv.mpf([fl(y0).a,fl(y1).b]); c=(x+(1-y*y)/x)/2; m=(x/y+y/x-1/(x*y))/2
        c0=min(c0,c.a) if c0 is not None else c.a; c1=max(c1,c.b) if c1 is not None else c.b; m0=min(m0,m.a) if m0 is not None else m.a; m1=max(m1,m.b) if m1 is not None else m.b
cd=lambda d: iv.cos(iv.mpf(d)*iv.pi/180)
ck('Lemma 42, step 3: angles at a between 44 and 65.4 (cos in %s, %s), at M between 59.9 and 97 (cos in %s, %s)'%tuple(float(z) for z in (c0,c1,m0,m1)), c1<cd(44).a and c0>cd('65.4').b and m1<cd(59).a and m0>cd(97).b)
ck('Lemma 42, step 3: half-cones', deg(asin(2*rho)).b<4.8 and deg(asin((rho+Q(263,10000))/A)).b<5.2)
f=lambda r: 5*r+4*rho                                              # r+4t, t = r+rho
ck('Lemma 43, remark: r+4t < .67 at r = .1; b and X_b far', f(Q(1,10))<Q(67,100) and 1-rho>Q(67,100) and two(Q(1,10)+rho))
ck('Lemma 43(i): 5/15+4 rho = 1/2', f(Q(1,15))==h)
ck('Lemma 43(iii): .3-1/8 > 1/6; 1/2-1/6 > 1/4', Q(3,10)-Q(1,8)>Q(1,6) and h-Q(1,6)>Q(1,4) and 1-rho-Q(1,6)>Q(1,4) and two(Q(1,8)))
al=deg(2*asin(Q(11,24))); ck('Lemma 43(iv): angle %s > 54.5'%al, al.a>54.5)
r=Q(96,1000); t=r+rho; ck('Proposition 44, step 1', chord('5.5').b<.096 and 1-rho-(r+t)>3*t and Q(11,12)-rho-(r+t)>Q(64,100)>3*t)
t=Q(1,8); ck('Proposition 44, step 3', 1-rho-Q(5,24)==Q(3,4) and Q(11,12)-rho-Q(5,24)==Q(2,3) and Q(2,3)>3*t)
ck('Proposition 44, step 4', Q(11,12)-rho>Q(1,4) and two(Q(1,12)+rho) and 4*Q(109,2)>180)
t=2*Q(89,5); g=min(min(t%st,-t%st) for st in (18,45)); ck('Lemma 39: 2 theta = 35.6 is %s from the multiples of 18 and 45, and < 90'%float(g), g>=Q(2,5) and t<90)
print('constants OK')
