# Rigid 5-point shapes on a line, exact. z=(u,h) off the line, s=u^2+h^2; |z-t|^2=s-2ut+t^2, so every condition is linear in (u,s).
# Prints for each shape the number of pairs (u,s) with h^2>0 satisfying all scalene triples; each pair gives two points.
from itertools import combinations
import sympy as sp
from fractions import Fraction as F
R=sp.symbols('r')
def solve(ts,ops):
    red,inv,iszero,key=ops
    n=len(ts); D={}
    ad=lambda i,j:red((ts[j]-ts[i])**2)
    tri=[t for t in combinations(range(n),3) if len({key(ad(t[0],t[1])),key(ad(t[1],t[2])),key(ad(t[0],t[2]))})==3]
    atoms={}
    for i in range(n):
        for t in tri:
            if i in t:
                for a,b in combinations(t,2):
                    c=red(ad(a,b)-ts[i]**2); atoms[(key(red(-2*ts[i])),key(sp.Integer(1)),key(c))]=(red(-2*ts[i]),sp.Integer(1),c)
    for i,j in combinations(range(n),2):
        c=red(ts[i]+ts[j]); atoms[('ax',key(c))]=(sp.Integer(2),sp.Integer(0),c)
    A=list(atoms.values()); pts={}
    for x,y in combinations(A,2):
        d=red(x[0]*y[1]-x[1]*y[0])
        if iszero(d): continue
        e=inv(d); u=red((x[2]*y[1]-x[1]*y[2])*e); s=red((x[0]*y[2]-x[2]*y[0])*e); pts[(key(u),key(s))]=(u,s)
    good=[]
    for u,s in pts.values():
        d=[key(red(s-2*u*t+t**2)) for t in ts]
        if all(len({d[a],d[b],d[c],key(ad(a,b)),key(ad(b,c)),key(ad(a,c))})<6 for a,b,c in tri): good.append((u,s))
    # single-atom coverage check
    for i in range(n): assert not all(i in t for t in tri)
    for i,j in combinations(range(n),2):
        assert not all(any(key(red(ts[a]+ts[b]))==key(red(ts[i]+ts[j])) for a,b in combinations(t,2)) for t in tri)
    return A,good
rat=(lambda x:sp.Rational(x),lambda x:1/x,lambda x:x==0,lambda x:x)
shapes=[(0,1,2,3,4),(0,1,2,3,5),(0,1,2,3,6),(0,1,2,4,5),(0,1,2,4,7),(0,1,3,5,6),(0,1,4,7,8),(0,1,5,9,10),(0,2,3,4,6),(0,2,4,5,8),(0,2,5,8,10),(0,2,7,12,14),(0,2,9,16,18),(0,3,4,5,8),(0,3,5,7,10),(0,4,5,6,10),(0,4,7,10,14),(0,4,9,14,18),(0,6,7,8,14),(0,8,9,10,18)]
if __name__=="__main__":
    best=0
    for sh in shapes+[(0,1,2,3,4,5)]:
        g=[(u,s) for u,s in solve([sp.Integer(x) for x in sh],rat)[1] if s-u*u>0]; best=max(best,len(g)); print(sh,len(g))
    print("largest number of (u,s) pairs with h^2>0:",best)
