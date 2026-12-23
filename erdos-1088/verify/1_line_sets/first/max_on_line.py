# Largest tame set on a line, exact rational arithmetic. Extremes 0 and 1, a third point x (not 1/2; by reflection x<1/2);
# all other points are among 15 linear forms a+bx. Every special x and one sample in every gap is searched.
from fractions import Fraction as F
from itertools import combinations
import sys
T=[(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]
sub=lambda p,q:(p[0]-q[0],p[1]-q[1]); add=lambda p,q:(p[0]+q[0],p[1]+q[1])
D=[sub(p,q) for p,q in combinations(T,2)]
C=set(T)
for p,q in combinations(T,2): C.add(((p[0]+q[0])/2,(p[1]+q[1])/2))
for p in T:
  for d in D: C.add(add(p,d)); C.add(sub(p,d))
C=sorted(C); print("forms",len(C))
def tame4(q):
  d=[abs(a-b) for a,b in combinations(q,2)]; return len(set(d))<6
def best(P,base):
  P=sorted(P); O=[p for p in P if p not in base]; b=[list(base)]
  def rec(S,i):
    if len(S)>len(b[0]): b[0]=S[:]
    if len(S)+len(O)-i<=len(b[0]): return
    p=O[i]
    if all(tame4((p,)+t) for t in combinations(S,3)): rec(S+[p],i+1)
    rec(S,i+1)
  rec(list(base),0); return b[0]
df=set(sub(p,q) for p in C for q in C if p!=q)
X=set()
df=list(df)
for a,b in combinations(df,2):
  e=sub(a,b)
  if e[1]!=0:
    x=-e[0]/e[1]
    if 0<x<F(1,2): X.add(x)
# generic x: any interval point not in X (forms order irrelevant, but [0,1] membership matters): sample midpoints of every gap
Xs=sorted(X); g=[(a+b)/2 for a,b in zip([F(0)]+Xs,Xs+[F(1,2)])]
print("special x",len(Xs))
m={}
for x in Xs+g:
  P={a+b*x for a,b in C}; P={p for p in P if 0<=p<=1}
  s=best(P,(F(0),F(1),x)); m.setdefault(len(s),[]).append(sorted(s))
k=max(m); print("L =",k); 
for s in m[k]:
  import math
  l=math.lcm(*[f.denominator for f in s]); print([int(f*l) for f in s])
