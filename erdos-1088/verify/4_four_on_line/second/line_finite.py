# Finite points for {0,1,2,3}: conditions (a u + b s = c), s=u^2+h^2, one for each scalene triple, no single one serving both.  exact.
from fractions import Fraction as F
import itertools as it
def conds(T):
    g={abs(a-b) for a,b in it.combinations(T,2)}
    return {('b',a+b) for a,b in it.combinations(T,2)}|{('c',a,r) for a in T for r in g}
def row(c): return (F(2),F(0),F(c[1])) if c[0]=='b' else (F(-2*c[1]),F(1),F(c[2]**2-c[1]**2))
A,B=conds((0,1,3)),conds((0,2,3)); free=A&B; assert free=={('b',3)}|{('c',a,r) for a in(0,3) for r in(1,2,3)}
P=set()
for x in A-free:
    for y in B-free:
        a,b,c=row(x); d,e,f=row(y); D=a*e-b*d
        if D==0: assert (a,b,c)!=(d,e,f) and (x[0]=='b'==y[0]); continue
        u,s=(c*e-b*f)/D,(a*f-c*d)/D
        if s>u*u and u!=F(3,2): P.add((u,s))
Q=[(u,s) for u,s in sorted(P) if all(row(r)[0]*u+row(r)[1]*s!=row(r)[2] for r in free)]
import sys
print(len(P),'pairs, off the free circles',len(Q),file=sys.stderr)
for u,s in Q:
    h=float(s-u*u)**.5; print(repr(float(u)),repr(h)); print(repr(float(u)),repr(-h))
