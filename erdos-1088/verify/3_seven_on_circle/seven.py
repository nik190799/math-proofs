# O in S and at least 7 points of S on one circle about O. Seven of them form one of the 38 shapes of tame_on_circle.py (all are subsets of regular polygons).
# For each shape: the points z != O satisfying a condition for every scalene triple, and the largest set of pairwise compatible ones.
# 40 digits, tolerance 1e-15; the smallest distance between different points (last column) is above .4. usage: seven.py 7
import itertools as it, sys
from fractions import Fraction as F
from mpmath import mp, mpf, mpc, sqrt, cos, sin, pi, fabs
import networkx as nx
import tame_on_circle as K
mp.dps=40; TOL=mpf(10)**-15
def shapes(n):
    x,y,z=[[F(int(i==j)) for j in range(4)] for i in (1,2,3)]; G=[x,y,z,[F(1),F(-1),F(-1),F(-1)]]; fl=set()
    for e in K.quad_eqs(*G):
        H=K.subst(G,e)
        if H and K.positive(H): fl.add(K.norm(H))
    for k in range(4,n): fl=K.extend(K.maximal(fl))
    return [[g[0] for g in G] for G in K.maximal(fl) if len(G[0])==1]
def run(g):
    from math import lcm
    N=lcm(*[x.denominator for x in g]); a=[int(sum(g[:i],F(0))*N) for i in range(len(g))]; n=len(a)
    P=[mpc(cos(2*pi*k/N),sin(2*pi*k/N)) for k in a]; ch=lambda i,j: min((a[i]-a[j])%N,(a[j]-a[i])%N); r2=lambda d: 4*sin(pi*d/N)**2
    TR=[]
    for T in it.combinations(range(n),3):
        d={ch(i,j) for i,j in it.combinations(T,2)}
        if len(d)==3: TR.append(({(0,(a[i]+a[j])%N) for i,j in it.combinations(T,2)}|{(1,i,x) for i in T for x in d},T,d))
    C=set().union(*[t[0] for t in TR]); assert not any(all(c in t[0] for t in TR) for c in C),'free curve'
    pts=[]
    def inter(c,e):
        if c[0]==1 and e[0]==0: c,e=e,c
        if c[0]==0:
            if e[0]==0: return []                                   # only O
            u=mpc(cos(pi*c[1]/N),sin(pi*c[1]/N)); m=(P[e[1]]*u.conjugate()).real; D=m*m-1+r2(e[2])
            if D<-TOL: return []
            D=sqrt(max(D,0)); return [(m+D)*u,(m-D)*u]
        if c[1]==e[1]: return []
        v=P[e[1]]-P[c[1]]; d=abs(v)**2; x=(d+r2(c[2])-r2(e[2]))/(2*d); h=r2(c[2])/d-x*x
        if h<-TOL: return []
        h=sqrt(max(h,0)); return [P[c[1]]+v*mpc(x,h),P[c[1]]+v*mpc(x,-h)]
    ok=lambda z: all(any(fabs(D[i]-D[j])<TOL for i,j in it.combinations(T,2)) or any(fabs(D[i]-r2(x))<TOL for i in T for x in d) for _,T,d in TR)
    for c in TR[0][0]:
        T2=next(t for t in TR if c not in t[0])
        for e in T2[0]:
            for z in inter(c,e):
                if abs(z)<TOL or any(abs(z-p)<TOL for p in P) or any(abs(z-w)<TOL for w in pts): continue
                D=[abs(z-p)**2 for p in P]
                if ok(z): pts.append(z)
    B=[mpc(0)]+P; sep=min([abs(x-y) for x,y in it.combinations(pts+B,2)])
    G=nx.Graph(); G.add_nodes_from(range(len(pts)))
    for i,j in it.combinations(range(len(pts)),2):
        z,w=pts[i],pts[j]
        if all(any(fabs(x-y)<TOL for x,y in it.combinations([abs(z-p),abs(z-q),abs(w-p),abs(w-q),abs(z-w),abs(p-q)],2)) for p,q in it.combinations(B,2)): G.add_edge(i,j)
    w=max((len(c) for c in nx.find_cliques(G)),default=0)
    return N,a,len(pts),w,float(sep)
if __name__=='__main__':
    n=int(sys.argv[1]); best=0
    for g in shapes(n):
        r=run(g); best=max(best,r[3]); print(r,flush=True)
    print('RESULT: %d points of S on a circle about a point of S: |S| <= %d'%(n,1+n+best))
    sys.exit(0 if 1+n+best<=12 else 1)
