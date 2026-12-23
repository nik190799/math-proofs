# All tame 5-point sets on a line up to similarity, exact. Extremes 0 and 1, x a third point that is not the midpoint.
from fractions import Fraction as F
from itertools import combinations
def forms():
    # (p,q) meaning p+q*x : every y with {0,1,x,y} tame
    fs=set(); pts=[(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]
    add=lambda a,b:(a[0]+b[0],a[1]+b[1]); sub=lambda a,b:(a[0]-b[0],a[1]-b[1])
    ds=[sub(pts[1],pts[0]),sub(pts[2],pts[0]),sub(pts[1],pts[2])]
    for P in pts:
        for d in ds: fs.add(add(P,d)); fs.add(sub(P,d))
    for A,B in combinations(pts,2):
        s=add(A,B); fs.add((s[0]/2,s[1]/2))
    return fs-set(pts)
FS=sorted(forms())
def tame4(q):
    d=[abs(a-b) for a,b in combinations(q,2)]; return len(set(d))<6
allf=[(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]+FS
roots={F(0),F(1)}
diffs=[(a[0]-b[0],a[1]-b[1]) for a,b in combinations(allf,2)]
def root(p,q):
    if q!=0:
        r=-p/q
        if 0<r<1: roots.add(r)
for p in allf: root(*p); root(p[0]-1,p[1])
for d in diffs: root(*d)
for a,b in combinations(diffs,2):
    root(a[0]-b[0],a[1]-b[1]); root(a[0]+b[0],a[1]+b[1])
rs=sorted(roots); print(len(FS),"forms",len(rs),"special x")
cells=[(r,False) for r in rs if 0<r<1]+[((a+b)/2,True) for a,b in zip(rs,rs[1:])]
out={};fam=set()
for x,gen in cells:
    if x==F(1,2): continue
    base=[F(0),x,F(1)]
    c=sorted({p+q*x for p,q in FS if 0<p+q*x<1}-set(base))
    c=[y for y in c if tame4(base+[y])]
    for y,z in combinations(c,2):
        S=base+[y,z]
        if all(tame4(t) for t in combinations(S,4)):
            S=sorted(S); 
            den=1
            from math import lcm
            for s in S: den=lcm(den,s.denominator)
            T=tuple(int(s*den) for s in S); T=min(T,tuple(sorted(T[-1]-t for t in T)))
            (fam.add((T,x)) if gen else out.setdefault(T,x))
print("isolated shapes",sorted(out)); print("generic-cell hits (families):",len(fam),"all symmetric about their middle point:", all(T[0]+T[4]==T[1]+T[3]==2*T[2] for T,x in fam))
