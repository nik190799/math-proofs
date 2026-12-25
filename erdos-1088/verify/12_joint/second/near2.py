# S meets a line in {0,1,2,3}. Points of S on the six free circles (0,r),(3,r), r = 1,2,3, at distance 0 < delta <= 1/7 from the point e of {0,1,2,3}
# where the circle meets the segment. Exact rational intervals.
# Claim: no arc carries two points of S, and the 12 arcs together carry at most two. usage: near2.py [number of rho-intervals] LL DEN
# z=(e - w*D/(2r), +-delta*sqrt(1-D/(4r^2))), D=delta^2, e=c+w*r.  |z-x|^2 = (e-x)^2 + k_x D, k_x = 1 - w(e-x)/r   [exact]
import sys, itertools as it
from fractions import Fraction as F
N=int(sys.argv[1]) if len(sys.argv)>1 else 400
DEL=F(1,int(sys.argv[3])); D0=DEL*DEL
LL=int(sys.argv[2]); PT=(0,1,2,LL); DEN=int(sys.argv[3])
ARC=[(c,r,w,h) for c,r in ([(0,1),(0,2),(0,3),(3,1),(3,2),(3,3)] if LL==3 else [(1,1),(1,3),(4,1),(4,3)]) for w in (1,-1) for h in (1,-1)]
e=lambda a:a[0]+a[2]*a[1]
def k(a,x): return 1-F(a[2]*(e(a)-x),a[1])
class I:
    def __init__(s,a,b=None): s.a=F(a); s.b=F(a if b is None else b); assert s.a<=s.b
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(o); p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(min(p),max(p))
    __rmul__=__mul__
    def has0(s): return s.a<=0<=s.b
    def neg(s): return s.b<0
D=I(0,D0)
def pair(p,q,rho,same_arc_one=False):
    """can z on arc p (delta) and z' on arc q (rho*delta), rho in the interval, 0<rho<=1, 0<delta<=DEL, be compatible?"""
    rr=rho*rho; g=e(p)-e(q); al,be=F(p[2],2*p[1]),F(q[2],2*q[1])          # x-coordinates e-al*D, e'-be*D'
    S=I(1-D0*al*al,1)*I(1-D0*be*be,1)                                      # contains the product of the two square roots
    # |zz'|^2 = (g-al D+be rho^2 D)^2 + (h y-h' y')^2 = g^2 + D*W ; W = k_{e'}(p) + rho*V   (z'->e' as rho->0)
    #  y^2 = D(1-al^2 D), y'^2 = rho^2 D(1-be^2 rho^2 D)
    #  W = -2g al + 2g be rho^2 + D(al-be rho^2)^2 + 1-al^2 D + rho^2(1-be^2 rho^2 D) - 2hh' rho S
    #    = 1-2g al + rho*V,  V = rho*(1+2g be) - 2 al be D rho - 2hh' S
    V=rho*(1+2*g*be)-2*al*be*D*rho-2*p[3]*q[3]*S
    W=(1-2*g*al)+rho*V; assert 1-2*g*al==k(p,e(q))
    A={x:((e(p)-x)**2,'A',k(p,x)) for x in PT}; B={x:((e(q)-x)**2,'B',k(q,x)) for x in PT}; Z=(g*g,'Z',None)
    val=lambda t: I(t[2]) if t[1]=='A' else (rr*t[2] if t[1]=='B' else (W if t[1]=='Z' else I(0)))
    def eq(s,t):
        if s[0]!=t[0]: return ((s[0]-t[0])+D*(val(s)-val(t))).has0()
        u={s[1],t[1]}
        if len(u)==1: return s[2]==t[2]                                     # same point z: k delta^2 = k' delta^2
        if 'C' in u:
            o=s if t[1]=='C' else t
            return (o[2]==0) if o[1] in 'AB' else W.has0()
        if u=={'A','B'}:
            a,b=(s[2],t[2]) if s[1]=='A' else (t[2],s[2])
            if a==0 or b==0: return a==b
            if p==q and a==b and same_arc_one: return False                 # one arc, equal distance: the same point
            return (I(a)-rr*b).has0()
        o=s if t[1]=='Z' else t
        if o[1]=='A' and o[2]==1-2*g*al: return V.has0()                    # W-k = rho V, rho>0
        return (W-val(o)).has0()
    for x,y in it.combinations(PT,2):
        L=[A[x],A[y],B[x],B[y],Z,((x-y)**2,'C',0)]
        if not any(eq(s,t) for s,t in it.combinations(L,2)): return False
    return True
G=set(); rep={}
for p in ARC:
    for q in ARC:
        ok=[]
        for i in range(N):
            if pair(p,q,I(F(i,N),F(i+1,N)),same_arc_one=(p==q)): ok.append(i)
        if ok:
            G.add((p,q)); rep[p,q]=ok
for (p,q),ok in rep.items(): print(p[:2],p[3],q[:2],q[3],'rho in',[round(i/N,4) for i in (ok[0],ok[-1]+1)],len(ok))
open('arcs%d.txt'%LL,'w').write(''.join(f'{p[0]} {p[1]} {p[2]} {p[3]} {q[0]} {q[1]} {q[2]} {q[3]}\n' for p,q in G))
adj=lambda p,q:(p,q) in G or (q,p) in G
self_=[p for p in ARC if adj(p,p)]; print('arcs that may hold two points:',self_)
import networkx as nx
GG=nx.Graph(); GG.add_nodes_from(ARC); GG.add_edges_from((p,q) for p,q in G if p!=q); best=max(map(len,nx.find_cliques(GG)))
print('largest set of pairwise joined arcs',best,'=> RESULT', 'near points <= %d'%best if not self_ else 'not decided')
sys.exit(0 if not self_ and best<=2 else 1)
