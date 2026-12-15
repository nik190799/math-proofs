from math import gcd
import sys
def cls(c,n): c%=n; return min(c,n-c)
def run(n):
    N=n//2
    cand=[c for c in range(1,N+1) if gcd(c,n) in (1,2) and c!=N]
    units=set(c for c in cand if gcd(c,n)==1)
    def comp(p,q):
        if p==q: return True
        gp,gq=gcd(p,n),gcd(q,n)
        if gp==2 and gq==2: return False   # Lemma E
        if gp==2: p,q=q,p; gp,gq=gq,gp
        inv=pow(p,-1,n); c=q*inv%n
        if gq==1:
            return cls(c,n) in (1,cls(1+N,n),3,cls(pow(3,-1,n),n))
        else:
            ok = cls(c,n)==2 or (N%2==1 and cls(c,n)==cls(N+1,n)) or cls(3*c,n)==2
            return ok
    nb=[c for c in cand if c!=1 and comp(1,c)]
    cliques=[]
    def bk(R,P,X):
        if not P and not X: cliques.append(R); return
        for v in list(P):
            bk(R|{v}, {u for u in P if u!=v and comp(u,v)}, {u for u in X if u!=v and comp(u,v)})
            P=P-{v}; X=X|{v}
    bk({1},set(nb),set())
    shapes={}
    for t in units:
        sh={'{t,t+N}':[t,t+N],'{t,t+N,2t}':[t,t+N,2*t],'{t,2t}':[t,2*t],'{t,2t,3t}':[t,2*t,3*t],
            '{2t,3t,3t+N}':[2*t,3*t,3*t+N],'{t,3t,9t}':[t,3*t,9*t]}
        for k,v in sh.items():
            s=frozenset(cls(x,n) for x in v)
            shapes.setdefault(s,k)
    out=[]
    for C in cliques:
        out.append(shapes.get(frozenset(C),'UNNAMED:'+str(sorted(C))))
    return sorted(set(out))
from collections import defaultdict
agg=defaultdict(list)
for n in range(26,int(sys.argv[1]),2):
    if n%3==0: continue
    for s in run(n): agg[s].append(n)
for k,v in agg.items(): print(k, len(v), v[:8], 'mod4:',sorted(set(x%4 for x in v)))
