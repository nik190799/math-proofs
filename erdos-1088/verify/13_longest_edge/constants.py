# Numerical inequalities of Section 9 (Lemmas 35 to 56, Proposition 57), interval arithmetic (mpmath iv, outward rounding). Every line must print True.
from mpmath import iv, mp
import math
mp.prec=80
R=iv.mpf(1)/46; dl=iv.mpf('0.0217'); one=iv.mpf(1); h=one/2; ok=True
def T(n,c):
    global ok; c=bool(c); ok&=c; print(c,n)
asin=lambda x:float(x.b) if hasattr(x,'b') else x
T('dl<rho',(dl<R)); T('G1 45rho<1',45*R<1); T('G2/G8 23*dl<1/2',23*dl<h); T('G4e 23(rho+dl)<1',23*(R+dl)<1)
T('G3 45rho<1 (r=3rho)',15*3*R<1); T('f=5: .8507dl<rho',iv.mpf('.8507')*dl<R)
D=iv.mpf('.000472'); T('f=5: D(1-D)>dl^2 at .000472',D*(1-D)>dl**2); T('f=5 width: .588(1-D)/(2dl)>2',iv.mpf('.588')*(1-D)/(2*dl)>2)
lo=1-4*R
T('G4a (1-4rho)/sqrt3 > 8*3.01rho',lo/iv.sqrt(3)>8*iv.mpf('3.01')*R)
T('G4a far corner: 1-4rho-4*3.01rho > 8*3.01rho',lo-4*iv.mpf('3.01')*R>8*iv.mpf('3.01')*R)
t=iv.mpf('.074'); T('G4b .75-4t>6t, .75-t>3t',(iv.mpf('.75')-4*t>6*t) and (iv.mpf('.75')-t>3*t)); T('G4b use: 1-7rho>.75',1-7*R>iv.mpf('.75'))
T('G4c 1-4rho-2r > (1-(lo-2r))+... at r=.1055', lo-4*iv.mpf('.1055') > 1-lo+iv.mpf('.1055')*2)
T('apex radii 1-2rho-2dl>1-4rho',1-2*R-2*dl>lo)
# apex region
xl=(lo**2)/2; xh=1-xl; yl=iv.sqrt(lo**2-h**2); yh=iv.sqrt(iv.mpf(3))/2
# points with radii u,v in [lo,1]: x in [lo^2/2,1-lo^2/2]; y^2=u^2-x^2 >= min
y2=min(float((lo**2-h**2).a),float((lo**2-xh**2+0).a) if 0 else 9)
dx=xh-xl; T('apex region diam <= .196, +2rho<.25',iv.sqrt(dx**2+(yh-yl)**2)+2*R<iv.mpf('.25'))
print('  apex: x-width',dx,' y-range',yl,yh)
T('apex + .05 < .25',iv.sqrt(dx**2+(yh-yl)**2)+iv.mpf('.05')<iv.mpf('.25'))
# angles
def ang(p,q,o): 
    c=(p*p+q*q-o*o)/(2*p*q); return math.degrees(math.acos(float(c.b))),math.degrees(math.acos(float(c.a)))
print('  angle a b x for |ax|>=1-2rho',ang(one,one,1-2*R)); a=math.radians(60-ang(one,one,1-2*R)[0]); T('|ay|<=.05',2*math.sin(a/2)<.05-1e-6)
s=2*R; c=iv.sqrt((1+iv.sqrt(1-s*s))/2); T('chord of angle asin(2rho) <= 2.001rho',s/c<iv.mpf('2.001')*R)
# G6, x-coordinates (units of rho)
T('G6 1/2=23rho',True); e=iv.mpf('2.001')
xe=(e*R)**2/2; T('G6b x(e)<rho',xe<R); T('G6b 23-(1+3.001+6.002)>12.004',23-(1+iv.mpf('3.001')+iv.mpf('6.002'))>iv.mpf('12.004'))
# G7
r=iv.mpf('.1055'); T1=2*r+R; T2=T1+r+0*R
T('G7 9 far points: x', h-T1**2/2 > T1+r and h-R>T1+r); T('G7 far b-side, F',(1-R-T1>T1+r) and (lo-T1>T1+r)); print('  G7 radius',T1,'diam',T1+r)
# G9 closures, units rho, d=dl/rho<1
T('G9 alpha p: 23-7.002>12.004',23-iv.mpf('7.002')>iv.mpf('12.004')); T('G9 alpha q: 23-8.002>13.004',23-iv.mpf('8.002')>iv.mpf('13.004'))
T('G9 beta: 23-6>9',True); T('G9 cluster: 46-12.004-1 > 2*(12.004)+2',46-iv.mpf('13.004')>iv.mpf('26.008'))
# star part 6.5: triangle a0,b0,m
hm=iv.mpf('.25'); leg=iv.sqrt(hm**2+iv.mpf('.25')); an=math.degrees(math.atan(.5)); print('  end angle at h=.25',an,'apex',180-2*an)
T('6.5 deflection 9.4: 4.001rho/leg',float((iv.mpf('4.001')*R/leg).b)<math.sin(math.radians(9.4))-1e-9); print('  deflection',math.degrees(math.asin(float((iv.mpf('4.001')*R/leg).b))))
T('6.5 deflection 7.19: 3.001rho',float((iv.mpf('3.001')*R).b)<math.sin(math.radians(7.19)))
T('6.5 low: 4.002rho/.7561',float((iv.mpf('4.002')*R/iv.mpf('.7561')).b)<math.sin(math.radians(9.4)))
T('6.5 same side: 3/4+2rho(1/2+sqrt3/2)+2rho^2<1',iv.mpf('.75')+2*R*(h+iv.sqrt(iv.mpf(3))/2)+2*R*R<1)
print('  5|4 ratio of G5, X_a+f:',(R+(2*math.sin(math.radians(11))+R)/2)/iv.mpf('.94'))
print('ALL TRUE' if ok else 'SOMETHING FAILS')
