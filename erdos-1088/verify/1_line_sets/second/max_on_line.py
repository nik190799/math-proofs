# Tame n-sets on a line, n=5,6,7: intersect the linear relations between the gaps, keep subspaces with a positive point.
import itertools as I
from fractions import Fraction as F
from scipy.optimize import linprog
def add(R,v):
    v=list(map(F,v))
    for r in R:
        p=next(i for i,x in enumerate(r) if x)
        if v[p]: v=[a-v[p]*b for a,b in zip(v,r)]
    if not any(v): return R
    p=next(i for i,x in enumerate(v) if x); v=[a/v[p] for a in v]
    N=[tuple(a-r[p]*b for a,b in zip(r,v)) for r in R]+[tuple(v)]
    return tuple(sorted(N,reverse=True))
memo={}
def dead(R): # sound prune: a relation with all coefs >=0 (or <=0) kills positivity
    return any(all(x>=0 for x in r) or all(x<=0 for x in r) for r in R)
for n in (5,6,7):
    m=n-1; st={()}
    for S in I.combinations(range(n),4):
        gap=lambda i,j:[1 if i<=k<j else 0 for k in range(m)]
        x,y,z=[gap(S[i],S[i+1]) for i in range(3)]
        d=lambda a,b:[p-q for p,q in zip(a,b)]; s=lambda a,b:[p+q for p,q in zip(a,b)]
        ops=[d(x,y),d(y,z),d(x,z),d(x,s(y,z)),d(z,s(x,y))]
        st={T for R in st for T in (add(R,o) for o in ops) if not dead(T)}
    pos=[R for R in st if linprog([0]*m,A_eq=[[float(x) for x in r] for r in R],b_eq=[0]*len(R),bounds=[(1,None)]*m).status==0]
    top=set(pos)
    print(n,"subspaces",len(st),"with positive point",len(top),[[list(map(str,r)) for r in R] for R in top if n>5])
