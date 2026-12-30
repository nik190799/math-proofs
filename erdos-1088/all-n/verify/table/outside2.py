# Lemma 28 for {0..n-1}, exact: solution sets E of rank 0, 1, 2 of the equations 2pX-2qY-M=p^2-q^2; which of them, with (b), (c) or (d), meet all good 4-sets T?
import sys
from itertools import combinations as Co
from fractions import Fraction as F
from collections import defaultdict
n=int(sys.argv[1]) if len(sys.argv)>1 else 11
T=[t for t in Co(range(n),4) if len({b-a for a,b in Co(t,2)})==6]; al=(1<<len(T))-1
pt=[sum(1<<i for i,t in enumerate(T) if p in t) for p in range(n)]
df=[0]+[sum(1<<i for i,t in enumerate(T) if any(b-a==d for a,b in Co(t,2))) for d in range(1,n)]
ed=[(p,q) for p in range(n) for q in range(n)]

def cover(E):
    h=0
    for p,q in E: h|=pt[p]&pt[q]
    U=al&~h
    if not U: return 1
    if any(not(U&~d) for d in df): return 2
    if any(not(U&~d) for d in pt): return 3
    return 4 if any(not(U&~pt[p]&~pt[q]) for p,q in E) else 0
print("rank 0:",cover([]),"rank 1:",[(e,cover([e])) for e in ed if cover([e])])
row=lambda e:(2*e[0],-2*e[1],-1,e[0]**2-e[1]**2)
def rk2(u,v,w):
    d=lambda i,j,k:u[i]*(v[j]*w[k]-v[k]*w[j])-u[j]*(v[i]*w[k]-v[k]*w[i])+u[k]*(v[i]*w[j]-v[j]*w[i])
    return not d(0,1,2) and not d(0,1,3) and not d(0,2,3) and not d(1,2,3)
seen=set()
for e,f in Co(ed,2):
    if e[0]==f[0] and e[1]==f[1]: continue
    # quick bound: the flat contains e,f
    E=tuple(g for g in ed if rk2(row(e),row(f),row(g)))
    if E in seen: continue
    seen.add(E); c=cover(E)
    if c: print(c,E)
print("rank 2 flats",len(seen))
