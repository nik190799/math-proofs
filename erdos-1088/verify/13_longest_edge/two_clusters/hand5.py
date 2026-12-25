# hand5.py: finite inspections in the proof of Lemma 41 (a check, floating point).  (1) S5, P5, P4: no line is the axis of two disjoint mirror pairs with the fifth point OFF the axis.  Control: a planted set (rectangle + off point) is found.
# (2) circumradius of every non-collinear triple of S5, P5, P4 <= .8507 d.
from itertools import combinations as C
import numpy as np
w=lambda k:np.exp(2j*np.pi*k/5)
T={'S5':[0,1,1j,-1,-1j],'P5':[w(k) for k in range(5)],'P4':[0]+[w(k) for k in range(4)]}
def bad(Z):
    Z=np.array(Z,dtype=complex); out=[]
    for e,f in C(list(C(range(5),2)),2):
        if set(e)&set(f): continue
        g=(set(range(5))-set(e)-set(f)).pop(); (a,b),(c,d)=Z[list(e)],Z[list(f)]
        on=lambda z:abs(abs(z-a)-abs(z-b))<1e-9
        # same axis: c,d mirror images in bis(a,b)
        n=(b-a)/abs(b-a); m=(a+b)/2; mir=lambda z:z-2*((z-m)*np.conj(n)).real*n
        if abs(mir(c)-d)<1e-9 and not on(Z[g]): out.append((e,f,g))
    return out
ok=True
for k,Z in T.items():
    Z=np.array(Z,dtype=complex); d=max(abs(p-q) for p,q in C(Z,2)); R=[]
    for p,q,r in C(Z,3):
        ar=abs(((q-p)*np.conj(r-p)).imag)/2
        if ar>1e-9: R.append(abs(p-q)*abs(q-r)*abs(r-p)/(4*ar)/d)
    print(k,'bad axes',bad(Z),'max circumradius/d %.4f'%max(R)); ok=ok and not bad(Z) and max(R)<.8507
pl=len(bad([1+1j,-1+1j,2,-2,.3+3j])); print('planted',pl)
print('floating point, tolerance 1e-9:', 'OK' if ok and pl>0 else 'FAILED'); import sys; sys.exit(0 if ok and pl>0 else 1)
