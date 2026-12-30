# special.py "P a b c ..." FILE -> input for arcs: common curves of all good 5-sets and the isolated places (exact)
import sys,math
from itertools import combinations as Co
from fractions import Fraction as F
P=list(map(int,sys.argv[1].split()[1:])); out=open(sys.argv[2],'w')
G=[A for A in Co(P,5) if len({b-a for a,b in Co(A,2)})==10]
def cur(A): return {(0,a+b,0) for a,b in Co(A,2)}|{(1,i,b-a) for i in A for a,b in Co(A,2)}
K=[cur(A) for A in G]; com=set.intersection(*K)
on=lambda c,z: z[0]==c[1] if c[0]==0 else z[1]-z[0]*c[1]+c[1]**2==c[2]**2
def meet(c,d):
    if c[0]==d[0]==0 or (c[0]==d[0]==1 and c[1]==d[1]): return None
    if c[0]==1 and d[0]==1: s=F((c[1]**2-c[2]**2)-(d[1]**2-d[2]**2),c[1]-d[1]); q=c[2]**2-c[1]**2+s*c[1]
    else:
        l,k=(c,d) if c[0]==0 else (d,c); s=F(l[1]); q=k[2]**2-k[1]**2+s*k[1]
    return (s,q) if 4*q>s*s else None
Z=set()
for c in K[0]-com:
    k=min((k for k in K if c not in k),key=len)
    for e in k:
        z=meet(c,e)
        if z and z not in Z and not any(on(c1,z) for c1 in com) and all(any(on(c1,z) for c1 in kk) for kk in K): Z.add(z)
print(*(['P']+P),file=out)
for c in sorted(com): print(*(('c',c[1],c[2]) if c[0] else ('l',c[1])),file=out)
for s,q in sorted(Z): D=s.denominator*q.denominator; print('z',s*D,q*D,D,file=out)
