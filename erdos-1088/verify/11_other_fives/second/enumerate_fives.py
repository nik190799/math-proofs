# positions 0=x0<x1<..<x4<1 ; chords |xi-xj|; equality: u=v or u+v=1. Row reduce exact.
from fractions import Fraction as F
from itertools import combinations
import sys,json
drop=len(sys.argv)>1 and sys.argv[1]=='plant'
def form(i,j):   # xj-xi over vars x1..x4, const
    v=[F(0)]*5
    if j: v[j-1]+=1
    if i: v[i-1]-=1
    return v
def eqs(q):
    ch=[form(i,j) for i,j in combinations(q,2)]; r=[]
    for a,b in combinations(ch,2):
        r.append([p-s for p,s in zip(a,b)])
        if not drop:
            w=[p+s for p,s in zip(a,b)]; w[4]-=1; r.append(w)
    return r   # coef.x + const =0
def rref(rows):
    M=[r[:] for r in rows]; out=[]; c=0
    for c in range(4):
        p=next((r for r in M if r[c]!=0),None)
        if p is None: continue
        M.remove(p); k=p[c]; p=[x/k for x in p]
        M=[[a-r[c]*b for a,b in zip(r,p)] for r in M]
        out=[[a-r[c]*b for a,b in zip(r,p)] for r in out]+[p]
    if any(r[4]!=0 for r in M): return None
    return tuple(tuple(r) for r in out)
def clip(A):
    """open region of the affine space in 0<x1<..<x4<1: returns basis point+dirs and vertices, or None"""
    piv=[next(c for c in range(4) if r[c]!=0) for r in A]; free=[c for c in range(4) if c not in piv]
    def x(par):
        v=[F(0)]*4
        for c,p in zip(free,par): v[c]=p
        for r,c in zip(A,piv): v[c]=-r[4]-sum(r[f]*v[f] for f in free)
        return v
    n=len(free)
    def gaps(v): w=[F(0)]+v+[F(1)]; return [w[i+1]-w[i] for i in range(5)]
    # vertices of closed region: intersect n of 5 gap facets
    g0=gaps(x([F(0)]*n)); G=[]
    for k in range(n):
        e=[F(0)]*n;e[k]=F(1); G.append([a-b for a,b in zip(gaps(x(e)),g0)])
    V=set()
    for S in combinations(range(5),n):
        rows=[[G[k][s] for k in range(n)]+[F(0)]*(4-n)+[g0[s]] for s in S]
        R=rref(rows) if n else ()
        if R is None or len(R)<n: continue
        p=[None]*n
        for r in R: p[next(c for c in range(4) if r[c]!=0)]=-r[4]
        if all(g>=0 for g in gaps(x(p))): V.add(tuple(x(p)))
    if not V: return None
    m=[sum(v[i] for v in V)/len(V) for i in range(4)]
    if min(gaps(m))<=0: return None
    return V
Q=[eqs(q) for q in combinations(range(5),4)]
cache={}
def feas(A):
    if A not in cache: cache[A]=clip(A)
    return cache[A]
level={():1}; level=set([()])
for q in Q:
    nx=set()
    for A in level:
        for e in q:
            B=rref(list(map(list,A))+[e])
            if B is not None and feas(B): nx.add(B)
    level=nx; print(len(level),file=sys.stderr)
def contains(B,A): # A subset of B : every eq of B follows from A
    return all(rref(list(map(list,A))+[list(r)])==A for r in B)
lv=sorted(level,key=len); mx=[]
for A in lv:
    if not any(contains(B,A) for B in mx if len(B)<len(A)): mx.append(A)
def arcs(v): w=[F(0)]+list(v)+[F(1)]; return tuple(w[i+1]-w[i] for i in range(5))
def canon(A):
    V=[arcs(v) for v in feas(A)]; best=None
    for s in range(5):
        for r in (1,-1):
            k=tuple(sorted(tuple(v[(s+r*i)%5] for i in range(5)) for v in V))
            if best is None or k<best: best=k
    return best
C={}
for A in mx: C.setdefault((4-len(A),canon(A)),A)
from collections import Counter
print(Counter(4-len(A) for A in mx),Counter(k[0] for k in C),file=sys.stderr)
out=[[d,[[str(a) for a in v] for v in vs]] for d,vs in sorted(C)]
json.dump(out,open('fam%s.json'%('_plant' if drop else ''),'w'))
for d,vs in sorted(C): print(d,' | '.join(','.join(map(str,v)) for v in vs))
