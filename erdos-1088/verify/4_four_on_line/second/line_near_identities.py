# Numerical check of the two identities in line_near.py (random points).
import random,math
from fractions import Fraction as F
ARC=[(c,r,1 if c==0 else -1,h) for c in (0,3) for r in (1,2,3) for h in (1,-1)]
e=lambda a:a[0]+a[2]*a[1]
k=lambda a,x: 1-F(a[2]*(e(a)-x),a[1])
m=0
for _ in range(20000):
    p,q=random.choice(ARC),random.choice(ARC); d=random.uniform(0,1/7); r=random.random(); D=d*d
    pt=lambda a,d:(e(a)-a[2]*d*d/(2*a[1]),a[3]*d*math.sqrt(1-d*d/(4*a[1]**2)))
    z,w=pt(p,d),pt(q,r*d); assert abs(math.hypot(z[0]-p[0],z[1])-p[1])<1e-12
    g=e(p)-e(q); al,be=p[2]/(2*p[1]),q[2]/(2*q[1]); S=math.sqrt((1-al*al*D)*(1-be*be*r*r*D))
    V=r*(1+2*g*be)-2*al*be*D*r-2*p[3]*q[3]*S; W=1-2*g*al+r*V
    m=max(m,abs((z[0]-w[0])**2+(z[1]-w[1])**2-g*g-D*W)); 
    for x in range(4): m=max(m,abs((z[0]-x)**2+z[1]**2-(e(p)-x)**2-float(k(p,x))*D))
print('largest error of the two identities',m)

assert m<1e-11
