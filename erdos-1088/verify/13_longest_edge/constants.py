# constants.py: the numerical inequalities in Sections 9.2 to 9.5, as inequalities of rational numbers, the angles by interval arithmetic (mpmath). A check:
# the inequalities are proved in the text.  Any failure raises.
from fractions import Fraction as Q
from mpmath import iv, mp
iv.dps=30
rho=Q(1,16); s=Q(2,25); R=Q(29,200)
deg=lambda x: x*180/iv.pi
def asin(q):  # interval arcsine via atan enclosure
    x=iv.mpf(q.numerator)/q.denominator; y=x/iv.sqrt(1-x*x); return iv.atan2(y,iv.mpf(1))
def ck(n,c): print('ok ' if c else 'FAIL',n); assert c
cm=Q(15,32)-s
ck('Lemma 40: .7>.6; .3-rho>2rho; 13/16>3/8', Q(7,10)>Q(6,10) and Q(3,10)-rho>2*rho and 1-3*rho>6*rho)
ck('Lemma 41(i): 1/2-.16>.24', Q(1,2)-2*s>3*s)
ck('Lemma 41(ii): .8507*.08<.0681, 1-2*.0681>.08', Q(8507,10000)*s<Q(681,10000) and 1-2*Q(681,10000)>s)
# largest circumradius/diam of S5,P5,P4 : P4 R/(2cos72)/(2R sin72)=1/(4 cos72 sin72)=1/(2 sin144)
v=1/(2*iv.sin(iv.pi*144/180)); ck('P4 ratio %s < .8507'%v, v.b<0.8507)
ck('Lemma 42, distance of C: T<15/32 -> 1-T>T+rho; within C: .08<T+rho', 1-Q(15,32)==Q(15,32)+rho and s<2*rho)
ck('Lemma 42, C from a and b: %s'%float(cm), cm==Q(38875,100000))
a=deg(asin((rho+s)/Q(15,32))); ck('Lemma 42, sizes (5,3): angle %s <17.8'%a, a.b<17.8)
ck('Lemma 42, sizes (5,3): cross > inside', cm-rho>2*rho)
T=Q(7,32)
ck('Lemma 42, step 1: bis 1/2-T>=T+rho, p 1-T-rho, Xb 1-T-rho', Q(1,2)-T==T+rho and 1-T-rho>T+rho)
ck('Lemma 42, step 1: 7/32-.08>1/8', T-s>2*rho)
ck('Lemma 42, step 2: diam 3/16 < 3/8, 1-3/16', 3*rho<Q(3,8) and 3*rho<1-3*rho)
a=deg(asin(3*rho)); ck('Lemma 42, step 2: angle %s <17.8'%a, a.b<17.8)
d=R+rho
ck('Lemma 43(a): diam %s< C dist %s, bis %s, Xb'%(float(d),float(cm-R),float(Q(1,2)-R)), d<cm-R and d<Q(1,2)-R and d<1-d)
a=deg(asin(d)); ck('Lemma 43(a): angle %s <17.8'%a, a.b<17.8)
ck('Lemma 43(b): rho+.08=.1425<.145', rho+s<R)
al=2*deg(asin(Q(7,16))); ch=2*iv.sin((60-al)/2*iv.pi/180)
ck('Proposition 44: angle of chord 7/8 = %s; complement chord %s <.145'%(al,ch), ch.b<0.145)
ck('Proposition 44: 5 angles > 180, %s'%(5*al), (5*al).a>180)
t=2*Q(89,5); g=min(min(t%st,-t%st) for st in (18,45)); ck('Lemma 39: 2 theta = 35.6 is %s from the multiples of 18 and 45, and < 90'%float(g), g>=Q(2,5) and t<90)
print('constants OK')
