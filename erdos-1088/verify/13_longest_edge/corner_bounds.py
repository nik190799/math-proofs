# corner_bounds.py: the case h < 1/4 of (5.6), the proof of Proposition 57: bounds for the point l_1, in interval arithmetic.
from mpmath import iv, mp
import math
mp.prec=80
rho=iv.mpf(1)/46
# l=(1/2+u, y), q1=(1/2+dx,-k), |dx|<=rho, -rho<=k<=1/4+rho, |l q1|=1, l above; u>=0 wlog.
# y = sqrt(1-(u-dx)^2)-k ; lens: (1/2+u)^2+y^2<=1.   lower bound y>=Y(u)=sqrt(1-(u+rho)^2)-1/4-rho (decreasing in u), upper bound y<=sqrt(1-(1/2+u)^2)
N=20000; ymin=9;umax=0;dmin=9
A1=[9,-9];A2=[9,-9];AP=[9,-9]; Ymax=0
deg=lambda z:float(z)*180/math.pi
for i in range(N//2):
    u=iv.mpf([i,i+1])/N
    w=1-(u+rho)**2
    lo=iv.sqrt(w)-iv.mpf(1)/4-rho; hi2=1-(iv.mpf(1)/2+u)**2
    if hi2.b<0: continue
    hi=iv.sqrt(iv.mpf([max(0,hi2.a),hi2.b]))
    if lo.a>hi.b: continue
    L,H=lo.a,hi.b
    y=iv.mpf([L,H]); ymin=min(ymin,float(L)); umax=max(umax,float(u.b))
    near=iv.sqrt((iv.mpf(1)/2-u)**2+iv.mpf(L)**2); dmin=min(dmin,float(near.a))
    # angle at far end and near end, at l
    far=(math.atan2(float(L),.5+float(u.b)),math.atan2(float(H),.5+float(u.a))); nea=(math.atan2(float(L),.5-float(u.a)),math.atan2(float(H),.5-float(u.b)))
    A1=[min(A1[0],far[0]),max(A1[1],nea[1])]
    AP=[min(AP[0],math.pi-far[1]-nea[1]),max(AP[1],math.pi-far[0]-nea[0])]
e=1e-9
print('height >=',ymin,'u<=',umax,'dist to ends >=',dmin,'angles at ends in',deg(A1[0])-e,deg(A1[1])+e,'at l in',deg(AP[0])-e,deg(AP[1])+e)
