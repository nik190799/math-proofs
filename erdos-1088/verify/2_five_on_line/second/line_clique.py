# exact pair compatibility + max clique for rigid shapes; h^2>0 exact
import itertools as I, networkx as nx
from fractions import Fraction as Fr
from line_ref import *
def fr(x): return Fr(int(x.p),int(x.q))
def eqdist(z,w,q):  # |z-w|^2==q, z=(u,H,sg) h=sg*sqrt(H)
    A=(z[0]-w[0])**2+z[1]+w[1]-q      # A = 2 sg sg' sqrt(HH')
    s=z[2]*w[2]
    return A*A==4*z[1]*w[1] and (A>0)==(s>0) and A!=0
def d2(z,t): return (z[0]-t)**2+z[1]
def compat(z,w,T):
    for i,j in I.combinations(T,2):
        ds=[Fr(i-j)**2,d2(z,i),d2(z,j),d2(w,i),d2(w,j)]
        if len(set(ds))<5: continue
        if any(eqdist(z,w,q) for q in ds): continue
        return False
    return True
if __name__=="__main__":
    for T in [(0,1,2,3,4),(0,2,3,4,6),(0,1,2,3,5),(0,1,2,3,6),(0,1,2,4,5),(0,1,2,4,7),(0,2,4,5,8),(0,1,2,3,4,5)]:
        P,_,_=points(F(),[Q([t]) for t in T]); V=[]
        for X,Y,W in P:
            u=fr(X[0])/fr(W[0]); H=fr(Y[0])/fr(W[0])-u*u
            if H>0: V+=[(u,H,1),(u,H,-1)]
        G=nx.Graph(); G.add_nodes_from(V)
        G.add_edges_from((a,b) for a,b in I.combinations(V,2) if compat(a,b,T))
        m=max(map(len,nx.find_cliques(G)),default=0)
        print(T,"pairs h^2>0:",len(V)//2,"points",len(V),"max clique",m,"=> |S|<=",len(T)+m)
    # symmetric family, exact exclusion of h=0
    best={}
    from collections import Counter
    def cnt(K,x):
        P,_,_=points(K,sym()); off=[p for p in P if not K.z(p[1]*p[2]-p[0]**2)]
        return len(P),len(off),(real(off,x) if x is not None else None)
    print("generic all/offline:",cnt(F(),None))
