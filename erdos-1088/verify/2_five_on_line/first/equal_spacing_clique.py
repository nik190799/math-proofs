# Largest pairwise compatible set of points off the line for {0,1,2,3,4} and {0,1,2,3,4,5}. Exact rational arithmetic.
from line5 import solve,rat
import sympy as sp
from fractions import Fraction as F
from itertools import combinations
import sys
def clique(sh):
    g=[(F(int(u.p),int(u.q)),F(int(s.p),int(s.q))) for u,s in solve([sp.Integer(x) for x in sh],rat)[1] if s-u*u>0]
    Z=[(u,s-u*u,sg) for u,s in g for sg in (1,-1)]
    def eq(z,w,c): # |z-w|^2 == c, c rational
        A=(z[0]-w[0])**2+z[1]+w[1]-c      # need A = 2*sgn*sqrt(hz*hw)
        return A*A==4*z[1]*w[1] and (A>0)==(z[2]*w[2]>0)
    d=lambda z,t:(z[0]-t)**2+z[1]
    def ok(z,w):
        for i,j in combinations(sh,2):
            v=[F((i-j)**2),d(z,i),d(z,j),d(w,i),d(w,j)]
            if len(set(v))==5 and not any(eq(z,w,c) for c in v): return False
        return True
    n=len(Z); adj=[{j for j in range(n) if j!=i and ok(Z[i],Z[j])} for i in range(n)]
    best=[0]
    def ex(R,P,X):
        if not P and not X: best[0]=max(best[0],R); return
        p=max(P|X,key=lambda v:len(P&adj[v]))
        for v in list(P-adj[p]): ex(R+1,P&adj[v],X&adj[v]); P=P-{v}; X=X|{v}
    ex(0,set(range(n)),set()); return n,best[0]
print(clique((0,1,2,3,4)),clique((0,1,2,3,4,5)))
