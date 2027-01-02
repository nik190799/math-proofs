# Points of S\A near the line l (chapter lines5-sets.md: Lemmas 1, 2, 5, 6, 7). m = half integer, D(m) = closed disc of radius 1/8 about m.
# usage: near.py strong a0..a4 -> the half integers m outside A such that two points of S in D(m) with the same type are always mirror images in l (Lemma 1)
import sys
from itertools import combinations
from fractions import Fraction as F
import networkx as nx
from collections import defaultdict
dd=lambda q:[abs(x-y) for x,y in combinations(q,2)]
_K={}
def memo(f): # cache; lists (A, TR) are identified by their content through goods()
    def g(*a):
        k=(f.__name__,)+tuple(id(x) if isinstance(x,list) else x for x in a)
        if k not in _K:_K[k]=(f(*a),a)   # keeps the arguments alive, so that an id is never used twice
        return _K[k][0]
    return g
_G={}
def goods(A):
    k=tuple(A)
    if k not in _G:_G[k]=[t for t in combinations(A,3) if len(set(dd(t)))==3]
    return _G[k]
def types(A,m):return [None]+[c for c in A if c!=m and abs(m-c) in dd(A)]  # None: y on no special curve through m except perhaps x=m; c: y on the circle about c through m. All points of S\A in D(m)
@memo
def usable(q,m,ty): # T+y has no defect for all points y of S of this type near m (T does not contain m, |mt| different, no |yt| in d(T))
    if m in q or len({abs(m-t) for t in q})<3:return False
    return ty is None or ty=="L" or not(ty in q and abs(m-ty) in dd(q))
@memo
def only_mirror(TR,m,a,b): # two points y (type a), z (type b) in D(m) must be mirror images in l. Every usable T must meet e={t:|yt|=|zt|}; if y,z are no mirror images e has at most one element.
    # a=b=c: c is in e, so e={c}; a!=b: e holds neither a nor b (else y or z would lie on two special curves)
    U=[set(q) for q in TR if usable(q,m,a) and usable(q,m,b)]
    if a=="L" and b=="L":return bool(U)          # y,z on the line x=m
    if a is not None and a==b:return any(a not in q for q in U)
    U=[q-{a,b} for q in U]
    return bool(U) and not set.intersection(*U)
@memo
def strong(A,m):
    TR=goods(A);return m not in A and all(only_mirror(TR,m,a,a) for a in types(A,m))
def strongs(A):
    lo,hi=2*A[0]-A[-1]-1,2*A[-1]-A[0]+1;r=[];m=lo
    while m<=hi:
        if strong(A,m):r.append(m)
        m+=F(1,2)
    return r
@memo
def pmax(A,a): # Lemma 5: 2p, p = largest clique of maps
    TR=goods(A);tau={t:t-a for t in A};hit=lambda es,TT:all(any(x in q and y in q for x,y in es) for q in TT)
    E=[(t,s) for t in A for s in A if t!=a and s!=a and abs(tau[t])==abs(tau[s])];P={}
    for e in E:
        if hit([e],TR):return 999
    for e,f in combinations(E,2):
        if e[0]==f[0] or e[1]==f[1]:continue
        rho=(tau[e[0]]-tau[f[0]])/(tau[e[1]]-tau[f[1]]);P.setdefault((rho,2*rho*tau[e[1]]-2*tau[e[0]]),set()).update([e,f])
    P.pop((1,0),None);al=[k for k,v in P.items() if hit(v|({(a,a)} if a in A and k[1]==0 else set()),TR)]
    G=nx.Graph();G.add_nodes_from(al);G.add_edges_from((p,q) for p,q in combinations(al,2) if (q[0]/p[0],(q[1]-p[1])/p[0]) in al or (p[0]/q[0],(p[1]-q[1])/q[0]) in al)
    return 2*(1+max((len(c) for c in nx.find_cliques(G)),default=0))
@memo
def disccap(A,m): # Lemma 6: cap for the nonspecial points of S in the whole disc D(m) (radius 1/8); None: no statement. I = common points of all usable T: every two points (no mirror images) agree in the distance from exactly one c in I
    TR=goods(A);U=[set(q) for q in TR if usable(q,m,None)]
    if not U:return mapcap(A,m)
    if only_mirror(TR,m,None,None):return 2
    return {1:4,2:4,3:8}.get(len(set.intersection(*U)))
@memo
def mapcap(A,m): # Lemma 7: whole disc D(m), m in A, by the good T without m (also if |mt| repeat): 2p, p = largest clique of the maps (u,x)->(u+kappa x,rho x) whose own edges meet all these T
    TR=[q for q in goods(A) if m not in q];tau={t:t-m for t in A};hit=lambda es:all(any(x in q and y in q for x,y in es) for q in TR)
    if m not in A or not TR or 2*m not in {x+y for x,y in combinations(A,2)}:return None   # x!=0 is used: x=m must be a special line
    E=[(t,s) for t in A for s in A if t!=m and s!=m and abs(tau[t])==abs(tau[s])];P={}
    if any(hit([e]) for e in E):return None
    for e,f in combinations(E,2):
        if e[0]==f[0] or e[1]==f[1]:continue
        rho=F(tau[e[0]]-tau[f[0]])/(tau[e[1]]-tau[f[1]]);P.setdefault((rho,2*rho*tau[e[1]]-2*tau[e[0]]),set()).update([e,f])
    P.pop((1,0),None);al=[k for k,v in P.items() if hit(v)]
    G=nx.Graph();G.add_nodes_from(al);G.add_edges_from((p,q) for p,q in combinations(al,2) if (q[0]/p[0],(q[1]-p[1])/p[0]) in al or (p[0]/q[0],(p[1]-q[1])/q[0]) in al)
    return 2*(1+max((len(c) for c in nx.find_cliques(G)),default=0))
def onecircle(A,m):return m not in A and disccap(A,m)==4
@memo
def excl(TR,m,t1,n,t2):
    for q in TR:
        if not usable(q,m,t1) or not usable(q,n,t2):continue
        a={abs(m-t) for t in q};b={abs(n-t) for t in q}
        if not a&b and abs(m-n) not in a|b|set(dd(q)):return True
    return False
def fact0(A): # Fact 0
    T=[set(q) for q in goods(A)];D=[set(dd(q)) for q in goods(A)];six=[x-A[0] for x in A]!=[0,1,2,3,4]
    return not set.intersection(*T) and not (six and (set.intersection(*D) or any(all({t,s}<=q for q in T) for t,s in combinations(A,2))))
def lemma8(): # Lemma 8 (5): three angles a,b,c (unit: full turn) such that (+-a,+-b,c) is isosceles on a circle for all four choices of signs. True: two of the points are always equal up to the reflection in l, or lie on l
    from itertools import product
    from math import gcd
    forms=lambda s,t:[(2*s,-t,-1),(-s,2*t,-1),(-s,-t,2)]   # twice one angle = sum of the other two
    det=lambda u,v,w:u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0])
    deg=lambda a,b,c:any(2*x%1==0 for x in(a,b,c)) or any((x-y)%1==0 or (x+y)%1==0 for x,y in((a,b),(a,c),(b,c)))
    for M in product(*[forms(s,t) for s in(1,-1) for t in(1,-1)]):
        D=[abs(det(*M[:i],*M[i+1:])) for i in range(4)];D=[d for d in D if d]
        if not D:return False            # infinitely many solutions: not treated (does not occur)
        d=min(D);R=range(d)              # the angles are multiples of 1/d (Cramer's rule)
        for i in R:
            for j in R:
                for k in R:
                    if all((u[0]*i+u[1]*j+u[2]*k)%d==0 for u in M) and not deg(F(i,d),F(j,d),F(k,d)):return False
    return True
def lam(m,a,t):return F(t-a)/(m-a)   # y on the circle about a through m, |ym|=q: |yt|^2=(m-t)^2+q^2*lam(a,t)
if __name__=="__main__":
    A=[F(x) for x in sys.argv[2:7]]
    print(",".join(str(float(m)) for m in strongs(A)))
