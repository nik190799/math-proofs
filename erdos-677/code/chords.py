# Generate rational points on C: x^3 - x = 2y^3 - 2y by chord/tangent, report integral ones.
from fractions import Fraction as Fr
from itertools import combinations_with_replacement as cwr
def F(x,y): return x**3-x-2*y**3+2*y
def third(P,Q):
    (x0,y0),(x1,y1)=P,Q
    if P==Q:
        # tangent direction: (Fy, -Fx)
        Fx=3*x0**2-1; Fy=-6*y0**2+2
        dx,dy=Fy,-Fx
        if dx==0 and dy==0: return None
    else: dx,dy=x1-x0,y1-y0
    # F(x0+t dx, y0+t dy) = c3 t^3 + c2 t^2 + c1 t
    c3=dx**3-2*dy**3; c2=3*x0*dx**2-6*y0*dy**2
    if c3==0: return None
    s=-c2/c3  # sum of roots
    t = s-1 if P!=Q else s-0-0  # roots: 0,1,t  or 0,0,t
    R=(x0+t*dx,y0+t*dy); assert F(*R)==0; return R
pts={(Fr(a),Fr(b)) for a in(-1,0,1) for b in(-1,0,1)}|{(Fr(5),Fr(4)),(Fr(-5),Fr(-4))}
pts={p for p in pts if F(*p)==0}
H=lambda p:max(abs(c.numerator)+abs(c.denominator) for c in p)
for rnd in range(4):
    new=set()
    L=sorted(pts,key=H)[:400]
    for P,Q in cwr(L,2):
        R=third(P,Q)
        if R and H(R)<10**60: new.add(R)
    pts|=new
    print('round',rnd,'points',len(pts),'max height digits',len(str(max(H(p) for p in pts))))
ints=sorted((int(x),int(y)) for x,y in pts if x.denominator==1 and y.denominator==1)
print('integral points found:',ints)
