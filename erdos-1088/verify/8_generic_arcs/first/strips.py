# strips.py [PLANT]: exact proof that the strips left out in the charts 6, 11, 14 and 112 (function strip of certificate.cpp) lie in the images of the charts 103 to 112.
# (1) sympy: the maps of the covering charts composed with the inverse maps named below give the same (L,t) identically (pi is a symbol).
# (2) exact rationals, pi in [PL,PH]: the rectangle of the source chart is cut into cells; on each cell the quantity that defines the strip is enclosed, and the part of the
# cell in the strip is mapped into the rectangle of a covering chart of charts.json. The strips here contain those of the program.
# PLANT = 1 to 4 makes one covering chart smaller; the program must then end with FAIL (exit status 1).
import sys,json,sympy as sp
from fractions import Fraction as F
import os
J=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'charts.json'))); PL_=int(sys.argv[1]) if len(sys.argv)>1 else 0
R={k:(J[k][4],J[k][5]) for k in range(len(J))}
if PL_==1: R[104]=([0,.249],R[104][1])
if PL_==2: R[109]=(R[109][0],[-3.0,3.0])
if PL_==3: R[112]=(R[112][0],[0,.30])
if PL_==4: R[108]=([0,.2],R[108][1])
Fr=lambda v:F(str(v))
U,T,pi=sp.symbols('U T pi',real=True)
def fwd(k,u=U,tt=T):
    name,f,te,sg,L,Tr,n,e=J[k]; te=sp.Rational(te) if isinstance(te,str) else sp.nsimplify(te); CH=e.get('CH',0)
    LC0=sp.Rational(2,3)*pi
    if 'PI' in e: LC0=pi
    if 'LCV' in e: LC0=sp.Rational(e['LCV'],360)*pi
    if CH==7: return u, te+sg*tt
    assert CH==9; EP=[int(x) for x in e['EP'].split(',')]; LS=e.get('LS',1); LA=e.get('LA',0)
    m1=u**EP[0]*tt**EP[1]; tc=u**EP[2]*tt**EP[3]; Lj=LC0+LS*m1
    if LA==1: Lj+=LC0*tc
    if LA==2: Lj+=LC0*tc/(1-tc)
    if LA==3: Lj+=LC0*tc/2/(1-tc/2)
    if LA==6: Lj-=LC0*tc/(1+tc)
    if LA==4: Lj=LC0-m1; tc=-2*(m1/3+LS*u**EP[2]*tt**EP[3])/Lj
    assert LA in (0,1,2,3,4,6)
    return Lj, te+sg*tc
def same(k1,k2,inv,cond=None):  # fwd(k2)(inv(U,T)) == fwd(k1)(U,T) identically
    a=fwd(k1); b=fwd(k2,*inv); r=[sp.simplify(sp.together(x-y)) for x,y in zip(a,b)]; return all(v==0 for v in r)
w=sp.symbols('w',positive=True)
ok=True; log=[]
def chk(name,v): global ok; ok&=bool(v); log.append('%s %s'%(name,'ok' if v else 'FAILED'))
# (1) symbolic identities.  Strip 11: source (u,T) of chart 11; A=LC0/(1-T^2), B=-LC0/(1+T^2) in the variable u = x/d.
A=sp.Rational(2,3)*pi/(1-T**2); B=-sp.Rational(2,3)*pi/(1+T**2)
chk('11->103 (U=sqrt(u-A))', sp.simplify(fwd(103,sp.sqrt(w),T)[0]-fwd(11,w+A,T)[0])==0 and sp.simplify(fwd(103,sp.sqrt(w),T)[1]-fwd(11,w+A,T)[1])==0)
chk('11->104 (U=sqrt(A-u))', all(sp.simplify(x-y)==0 for x,y in zip(fwd(104,sp.sqrt(w),T),fwd(11,A-w,T))))
chk('11->105 (U=sqrt(u-B))', all(sp.simplify(x-y)==0 for x,y in zip(fwd(105,sp.sqrt(w),T),fwd(11,B+w,T))))
chk('11->106 (U=sqrt(B-u))', all(sp.simplify(x-y)==0 for x,y in zip(fwd(106,sp.sqrt(w),T),fwd(11,B-w,T))))
# strip 6: source (U,T) of chart 6, x = U^2, r = a/x with a = L(1-t)/2 - pi/3
L6,t6=fwd(6); x6=sp.pi*0+U**2; a6=L6*(1-t6)/2-pi/3; r6=pi*T/2-sp.Rational(1,3)-U**2*T/2
chk('6: x=pi-L', sp.simplify(pi-L6-x6)==0); chk('6: a/x = r', sp.simplify(a6/x6-r6)==0)
chk('6->109 (U=x, T=r/x)', all(sp.simplify(x-y)==0 for x,y in zip(fwd(109,x6,r6/x6),(L6,t6))))
chk('6->110 (U=r, T=x/r)', all(sp.simplify(x-y)==0 for x,y in zip(fwd(110,r6,x6/r6),(L6,t6))))
chk('6->111 (U=-r, T=-x/r)', all(sp.simplify(x-y)==0 for x,y in zip(fwd(111,-r6,-x6/r6),(L6,t6))))
# strip 14: source chart 14 (L=U, t=1-T); 112: U=(L-pi/3)/T, T112=sqrt(T)
d=sp.symbols('d',positive=True)
chk('14->112 (U=x/d, T=sqrt d)', all(sp.simplify(x-y)==0 for x,y in zip(fwd(112,U,sp.sqrt(d)),fwd(14,pi/3+U*d,d))))
C=(pi/6)/(1-T**2/2)
chk('112->107 (U=sqrt(u-C))', all(sp.simplify(x-y)==0 for x,y in zip(fwd(107,sp.sqrt(w),T),fwd(112,C+w,T))))
chk('112->108 (U=sqrt(C-u))', all(sp.simplify(x-y)==0 for x,y in zip(fwd(108,sp.sqrt(w),T),fwd(112,C-w,T))))
# (2) exact rationals
PL,PH=F(314159265358979,10**14),F(314159265358980,10**14); W=F(624,10**4); holes=[]
def inR(k,u0,u1,t0,t1): (a,b),(c,e)=R[k]; return Fr(a)<=u0 and u1<=Fr(b) and Fr(c)<=t0 and t1<=Fr(e)
def band(src,cA,ks,Tmax,umin,umax,NU=400,NT=64):
    # cells of (u,T), u in [umin,umax], T in [0,Tmax]; curve c(T) enclosed by cA(T0,T1)=(lo,hi); strip |u-c|<=W; + side -> ks[0] (U^2=u-c), - side -> ks[1]
    n=0
    for i in range(NT):
        t0,t1=Tmax*i/NT,Tmax*(i+1)/NT; clo,chi=cA(t0,t1)
        for j in range(NU):
            u0,u1=umin+(umax-umin)*j/NU,umin+(umax-umin)*(j+1)/NU; wl,wh=u0-chi,u1-clo
            if wh< -W or wl>W: continue
            n+=1
            p=(max(F(0),wl),min(W,wh)); q=(max(F(0),-wh),min(W,-wl))
            if p[0]<=p[1] and not inR(ks[0],F(0),sqrtup(p[1]),t0,t1): holes.append((src,ks[0],float(u0),float(t0)))
            if q[0]<=q[1] and not inR(ks[1],F(0),sqrtup(q[1]),t0,t1): holes.append((src,ks[1],float(u0),float(t0)))
    return n
def sqrtup(v):  # rational upper bound of sqrt(v)
    s=F(int((float(v))**.5*10**9)+1,10**9); assert s*s>=v; return s
n11=band(11,lambda a,b:(F(2,3)*PL/(1-a*a),F(2,3)*PH/(1-b*b)),(103,104),Fr(R[11][1][1]),Fr(R[11][0][0]),Fr(R[11][0][1]))
n11+=band(11,lambda a,b:(-F(2,3)*PH/(1+a*a),-F(2,3)*PL/(1+b*b)),(105,106),Fr(R[11][1][1]),Fr(R[11][0][0]),Fr(R[11][0][1]))
# strip 14 -> 112: |x| <= 4.09 d, 0 < d <= .1023: 112 needs |x/d| <= 4.09 (pointwise) and sqrt(d) <= .1023^(1/2)
chk('14 strip in 112', inR(112,F(-409,100),F(409,100),F(0),sqrtup(F(1023,10**4))))
n112=band(112,lambda a,b:(PL/6/(1-a*a/2),PH/6/(1-b*b/2)),(107,108),Fr(R[112][1][1]),Fr(R[112][0][0]),Fr(R[112][0][1]))
# strip 6: cells of (U6,T6); |r|<=.0198. Case A |r| <= B x (B = 109's T bound): 109 needs U=x<=U109max, |T|=|r|/x<=B.
# Case B B x<|r|<=.0198: 110/111 need U=|r|<=.0198 and T=x/|r|<1/B pointwise.
B=min(-Fr(R[109][1][0]),Fr(R[109][1][1])); NU,NT=200,300; n6=0
for i in range(NU):
    u0,u1=Fr(R[6][0][1])*i/NU,Fr(R[6][0][1])*(i+1)/NU; x0,x1=u0*u0,u1*u1
    for j in range(NT):
        t0,t1=Fr(R[6][1][1])*j/NT,Fr(R[6][1][1])*(j+1)/NT
        rl=PL*t0/2-F(1,3)-x1*t1/2; rh=PH*t1/2-F(1,3)-x0*t0/2
        if rh< -F(198,10**4) or rl>F(198,10**4): continue
        n6+=1
        if not inR(109,F(0),x1,-B,B): holes.append((6,109,float(u0),float(t0)))
        if max(abs(rl),abs(rh))>B*x0:   # case B possible in the cell
            m=min(F(198,10**4),max(abs(rl),abs(rh)))
            for k in (110,111):
                if not inR(k,F(0),m,F(0),1/B): holes.append((6,k,float(u0),float(t0)))
chk('strip 6 cells %d'%n6,not any(h[0]==6 for h in holes)); chk('strip 11 cells %d'%n11,not any(h[0]==11 for h in holes)); chk('strip 112 cells %d'%n112,not any(h[0]==112 for h in holes))
print('\n'.join(log)); print('holes',len(holes),holes[:5]); print('RESULT','COVERED' if ok else 'FAIL', 'plant',PL_)
sys.exit(0 if ok else 1)
