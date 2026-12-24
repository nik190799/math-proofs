# Interval check of the numerical inequalities used in the proof of Lemma 26 (mpmath.iv, outward rounded). Usage: inequalities.py [t0]  (default 1.0138)
import sys
from mpmath import iv, mp, mpf
iv.dps=30; mp.dps=40
up=lambda x: mp.make_mpf(x._mpi_[1])   # upper end of an interval as mpf
t0=mpf(sys.argv[1]) if len(sys.argv)>1 else mpf('1.0138')
PI=iv.pi
def cover(name,f,a,b,n):
    """f(interval)>0 on [a,b] by subdivision"""
    worst=None
    todo=[(a+(b-a)*k/n,a+(b-a)*(k+1)/n,0) for k in range(n)]
    while todo:
        lo,hi,d=todo.pop(); v=f(iv.mpf([lo,hi]))
        if mp.make_mpf(v._mpi_[0])>0: w=mp.make_mpf(v._mpi_[0]); worst=w if worst is None else min(worst,w)
        elif d>12: print("FAIL",name,"near",float(lo)); return False
        else: m=(lo+hi)/2; todo+=[(lo,m,d+1),(m,hi,d+1)]
    print("ok  ",name,"  min >=",float(mpf(worst))); return True
A=t0; B=up(PI/3)            # closed interval, contains pi/3 itself
s=lambda t:2*iv.sin(t/2)    # c1
e=lambda t:1-s(t)
R=[]
def T(n,f,k=200): R.append(cover(n,f,A,B,k))
T("I1 c2>1.05", lambda t:2*iv.sin(t)-iv.mpf('1.05'))
T("I2 c3>1.05", lambda t:2*iv.sin(3*t/2)-iv.mpf('1.05'))
T("I3 c1>.97 (eps<.03)", lambda t:s(t)-iv.mpf('.97'))
T("I4 lines p_ip_j, |i-j|=1,2, farther than .05 from O", lambda t:iv.cos(t)-iv.mpf('.05'))
T("I5 -(4s^2+2s-1)... factor of c3-c1-1 : 4s^2+2s-1>0", lambda t:s(t)**2+s(t)-1)
T("I6 cubic u^3-6u^2+9u-1>0, u=c1^2", lambda t:s(t)**6-6*s(t)**4+9*s(t)**2-1)
# tilt: eps>=.86 d  with d=pi/3-t  (eps = 1-cos(d/2)+sqrt3 sin(d/2) >= sqrt3 (d/2)(1-d^2/24))
d1=up(PI/3-t0)
R.append(cover("I7 sqrt3/2(1-d^2/24)-.86", lambda d:iv.sqrt(3)/2*(1-d*d/24)-iv.mpf('.86'),mpf(0),d1,50))
# I8: sqrt(2 c eps) cos(3d) > c sin(3d): divide by sqrt d: sqrt(2*.86) cos3d - 3 sqrt d > 0 (c<=1, sin3d<=3d)
R.append(cover("I8 sqrt(1.72 c)cos3d-3c sqrt d", lambda d:iv.sqrt(iv.mpf('1.72')*iv.mpf('.97'))*iv.cos(3*d)-3*iv.sqrt(d),mpf(0),d1,50))
# Step 4, units eps
T("I9 slope c1 sin(t-.04)>.79", lambda t:s(t)*iv.sin(t-iv.mpf('.04'))-iv.mpf('.79'))
T("I10 (cos t-1/2)<.79*.04", lambda t:iv.mpf('.79')*iv.mpf('.04')-(iv.cos(t)-iv.mpf('.5')))
T("I11 .08 c sin t-(2cos t-1)>.008", lambda t:iv.mpf('.08')*s(t)*iv.sin(t)-(2*iv.cos(t)-1)-iv.mpf('.008'))
def h(t,q): # |a-z1|^2/eps^2-1 at theta=q eps, bounds sin x in [x(1-x^2/6),x]
    E=iv.mpf([0,up(e(t))]); c=s(t); x=q*E; r=iv.mpf([mp.make_mpf((1-x*x/6)._mpi_[0]),1]); r4=r*r
    xa=1+c*q*q*E/2*r4      # (1-c cos th)/eps
    return 1+c*q*q*r4-2*(xa*iv.cos(t)+c*q*r*iv.sin(t))
T("I12 h(1.2)<0", lambda t:-h(t,iv.mpf('1.2')))
T("I13 h(3)>0", lambda t:h(t,iv.mpf(3)))
T("I14 1>.0016+.24+9(1-c)+.007 : D(w-u)<F(w)", lambda t:1-iv.mpf('.0016')-iv.mpf('.24')-9*e(t)-iv.mpf('.007'))
T("I14' 81 e^2/12<.007 : quartic term", lambda t:iv.mpf('.007')-81*e(t)**2/12)
T("I15 c^2*1.2^2*.999>1.002: D(w-u)>F(u)", lambda t:s(t)**2*iv.mpf('1.44')*iv.mpf('.999')-iv.mpf('1.002'))
T("I16 1-c1 sin^2 2t>0 : |a-z2|>eps", lambda t:1-s(t)*iv.sin(2*t)**2)
T("I17 1/2+|cos2t|-sin2t>0 : D(v)>eps^2", lambda t:iv.mpf('.5')-iv.cos(2*t)-iv.sin(2*t))
# Step 5, unequal family: E=eps in (0,.03], then (0,.0016]
E3=iv.mpf([0,'.03']); E1=iv.mpf([0,'.0016']); L=lambda x: mp.make_mpf(x._mpi_[0])>0
def P(n,x): ok=L(x); print("ok  " if ok else "FAIL",n,x); R.append(ok)
P("(*) root bound: x=2.24 beats x^2<=2.016x+.5", iv.mpf('2.24')**2-iv.mpf('2.016')*iv.mpf('2.24')-iv.mpf('.5'))
P("(*) .016 >= eps/(2c)", iv.mpf('.016')-E3/(2*(1-E3)))
P("(*) eps<=2.24*.05^2 gives R^2=1-eps-eps*x >= .99^2", 1-iv.mpf('.0056')*iv.mpf('3.24')-iv.mpf('.99')**2)
P("(*) 2.24*(.0513/1.98)^2<.0016", iv.mpf('.0016')-iv.mpf('2.24')*(iv.mpf('.0513')/iv.mpf('1.98'))**2)
P("(*) 2-10.5eps-.52Q^2>=1.98", 2-iv.mpf('10.5')*E1-iv.mpf('.52')*iv.mpf('.0007')-iv.mpf('1.98'))
P("(*) sqrt(1-3.24eps)*(1-g^2/8)+(1-g^2/8)>=1.997", (iv.sqrt(1-iv.mpf('3.24')*E1)+1)*(1-iv.mpf('.0259')**2/8)-iv.mpf('1.997'))
P("lines p_ip_j, t<=1.0138: cos(1.5207)>.05", iv.cos(iv.mpf('1.5207'))-iv.mpf('.05'))
for q in ('.668','.711'): P("(*) 1.09 >= 1.002(q/2+1/(2q)), q="+q, iv.mpf('1.09')-iv.mpf('1.002')*(iv.mpf(q)/2+1/(2*iv.mpf(q))))
P("(*) q range: .668^2<1/2.24", 1/iv.mpf('2.24')-iv.mpf('.668')**2); P("(*) .711^2>1/1.98", iv.mpf('.711')**2-1/iv.mpf('1.98'))
rt=iv.sqrt(2*E1); k=3*iv.sqrt(E1)/(iv.mpf('.86')*iv.sqrt(2)); d=E1/iv.mpf('.86')
P("(*) Small ordinates: cos3d > 1.1/sqrt2 + 3d/sqrt(2eps) + 3d*1.1 sqrt eps", iv.cos(3*d)-iv.mpf('1.1')/iv.sqrt(2)-k-3*d*iv.mpf('1.1')*iv.sqrt(E1))
print("ALL OK" if all(R) else "SOME FAILED")
