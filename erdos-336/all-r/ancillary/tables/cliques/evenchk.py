# Independent check of the even-n maximal-compatible-set statement (rules of Section 5.3).
# Compatibility written without modular inverses, straight from the rule text.
import sys
from math import gcd
def cls(x,n): x%=n; return min(x,n-x)
def build(n):
    N=n//2
    V=[t for t in range(1,N+1) if gcd(t,n) in (1,2)]
    def eq(a,b): return (a-b)%n==0 or (a+b)%n==0   # a ≡ ±b
    def comp(x,y):
        gx,gy=gcd(x,n),gcd(y,n)
        if gx==2 and gy==2: return False           # Lemma E: distinct gcd-2 classes never together
        if gx==1 and gy==1:
            return eq(y,3*x) or eq(x,3*y) or (N%2==0 and eq(y,(1+N)*x))
        if gx==2: x,y=y,x                          # x unit, y gcd 2
        return eq(y,2*x) or (N%2==1 and eq(y,(N+1)*x)) or eq(3*y,2*x)
    adj={v:set() for v in V}
    for i,a in enumerate(V):
        for b in V[i+1:]:
            if comp(a,b): adj[a].add(b); adj[b].add(a)
    return V,adj
def maxcliques(V,adj):
    out=[]
    def bk(R,P,X):
        if not P and not X: out.append(R); return
        u=max(P|X,key=lambda w:len(adj[w]&P))
        for v in list(P-adj[u]):
            bk(R|{v},P&adj[v],X&adj[v]); P=P-{v}; X=X|{v}
    bk(frozenset(),set(V),set())
    return out
def shapes(n):
    N=n//2; S=set()
    for t in range(1,n):
        if gcd(t,n)!=1: continue
        c=lambda z:cls(z,n)
        S.add(frozenset({c(t),c(t+N)})); S.add(frozenset({c(t),c(t+N),c(2*t)}))
        S.add(frozenset({c(t),c(2*t)})); S.add(frozenset({c(t),c(2*t),c(3*t)}))
        S.add(frozenset({c(2*t),c(3*t),c(3*t+N)}))
    return S
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for n in range(lo,hi+1,2):
    V,adj=build(n); sh=shapes(n)
    bad=[sorted(C) for C in maxcliques(V,adj) if any(gcd(c,n)==1 for c in C) and not any(C<=s for s in sh)]
    if bad: print(n,len(bad),bad[:6],flush=True)
print("done",lo,hi)
