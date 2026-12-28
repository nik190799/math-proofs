# pentagon_distance.py [LEVELS=5]: every box of kind (B) left by cross.py: all its positions are within R0 of four vertices of a regular pentagon with the diagonal 1 (floating point);
# then 3, 3, 3, 3 points are refuted for the radius R0+rho by two encodings.
import numpy as np, math, sys
from scipy.optimize import minimize
from cross import *
import cross
B,inv,F,g=cover(int(sys.argv[1]) if len(sys.argv)>1 else 5); m=np.minimum.reduce([z.h for z in g[4:]])>.45; x,y,dx,dy=[(z.l[m],z.h[m]) for z in g[:4]]
print('boxes',m.sum())
s=(5**.5-1)/2; c36=math.cos(math.radians(36)); s36=math.sin(math.radians(36)); s72=math.sin(math.radians(72))
# pentagon vertices with diagonal 1: circumradius 1/(2 sin 72)
Rc=1/(2*s72); V5=[(Rc*math.cos(2*math.pi*k/5),Rc*math.sin(2*math.pi*k/5)) for k in range(5)]
def worst(par,boxes,lab):
    t,tx,ty=par; w=0
    for (lx,hx,ly,hy),k in zip(boxes,lab):
        px=math.cos(t)*V5[k][0]-math.sin(t)*V5[k][1]+tx; py=math.sin(t)*V5[k][0]+math.cos(t)*V5[k][1]+ty
        w=max(w,math.hypot(max(abs(lx-px),abs(hx-px)),max(abs(ly-py),abs(hy-py))))
    return w
labs=[(p[0],p[1],p[2],p[3]) for p in I.permutations(range(5),4) if (p[0]-p[1])%5 in(2,3) and (p[2]-p[3])%5 in (2,3)]
W=0
for i in range(m.sum()):
    bx=[(0,0,0,0),(1,1,0,0),(x[0][i],x[1][i],y[0][i],y[1][i]),(dx[0][i],dx[1][i],dy[0][i],dy[1][i])]; best=9
    ctr=np.array([[(q[0]+q[1])/2,(q[2]+q[3])/2] for q in bx])
    for lab in labs:
        Q=np.array([V5[k] for k in lab]); c=ctr.mean(0); q=Q.mean(0); z=((ctr-c)@[1,1j]*np.conj((Q-q)@[1,1j])).sum(); t=np.angle(z); r=np.array([[math.cos(t),-math.sin(t)],[math.sin(t),math.cos(t)]]); T=c-r@q
        w=worst((t,*T),bx,lab)
        if w<best: best=w; arg=(t,*T,lab)
    if best>.03:
        o=minimize(worst,arg[:3],args=(bx,arg[3]),method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-7)); best=min(best,o.fun)
    W=max(W,best)
R0=W+1e-9; print('R0 =',R0,' R0+rho =',R0+1/46)
P=[V5[k] for k in (0,1,2,3)]; R=R0+1/46
import pentagon_first, pentagon_second
a=pentagon_first.solve(P,R,(3,3,3,3)); b=pentagon_second.solve(P,R,(3,3,3,3)); print('3,3,3,3 points satisfiable: first',a,' second',b)
c=pentagon_first.solve(P,R,(3,3,3,3),('notame',)); print('control without the condition on four points: satisfiable',c)
good=R<=.0533 and a is False and b is False and c is True; print('RESULT','as in Claim C17' if good else 'NOT AS CLAIMED'); sys.exit(not good)
