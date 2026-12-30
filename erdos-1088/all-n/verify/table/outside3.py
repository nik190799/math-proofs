# Lemma 28 for {0..n-1}, exact: solutions (X,Y,M) of three independent equations; which of them, with (b), (c) or (d), meet all good 4-sets T?
import sys
from itertools import combinations as Co
from fractions import Fraction as F
from collections import defaultdict
n=int(sys.argv[1]) if len(sys.argv)>1 else 11
T=[t for t in Co(range(n),4) if len({b-a for a,b in Co(t,2)})==6]; al=(1<<len(T))-1
pt=[sum(1<<i for i,t in enumerate(T) if p in t) for p in range(n)]
df=[0]+[sum(1<<i for i,t in enumerate(T) if any(b-a==d for a,b in Co(t,2))) for d in range(1,n)]
ed=[(p,q) for p in range(n) for q in range(n)]
sol={}
# eliminate M: differences of edges with a base edge
for a,(p,q) in enumerate(ed):
    lines=defaultdict(list)
    R=[(2*(p2-p),-2*(q2-q),(p2*p2-q2*q2)-(p*p-q*q)) for p2,q2 in ed[a+1:]]
    for i in range(len(R)):
        a1,b1,c1=R[i]
        for j in range(i):
            a2,b2,c2=R[j]; D=a1*b2-a2*b1
            if D: 
                x=(c1*b2-c2*b1); y=(a1*c2-a2*c1)
                X=F(x,D);Y=F(y,D); sol.setdefault((X,Y,2*p*X-2*q*Y-p*p+q*q),None)
print("rank 3 points",len(sol))
def ok(X,Y,M):
    E=[(p,q) for p,q in ed if 2*p*X-2*q*Y-M==p*p-q*q]; h=0
    for p,q in E: h|=pt[p]&pt[q]
    U=al&~h
    if not U: return 1
    if any(not(U&~d) for d in df) or any(not(U&~d) for d in pt): return 2
    return 3 if any(not(U&~pt[p]&~pt[q]) for p,q in E) else 0
half=lambda X: (2*X).denominator==1 and 1<=2*X<=2*n-3
by=defaultdict(list); 
for (X,Y,M) in sol:
    if half(X) or half(Y): continue      # on one of the 19 lines: left out
    if ok(X,Y,M): by[X].append((Y,M))
m=max(by.values(),key=len) if by else []
print("X values",len(by),"largest number of (Y,M) for one X",len(m)); 
for X in sorted(by,key=lambda X:-len(by[X]))[:6]: print(X,by[X][:6])
