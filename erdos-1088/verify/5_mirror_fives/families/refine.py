# At one special t (root r of f): remove points certified not real, on the circle or on the axis; merge points proved equal; clique with balls.
import sys, pickle
name=sys.argv[1]; LIM=int(sys.argv[2])
import lines as L
from lines import *
two,ext=pickle.load(open(name+'.pkl','rb')); pts=[]
for c in two:
    for z,zb in points(c):
        if (z*zb-rat(I(1))).z() or (z-zb).z() or z.z() or any((z-y).z() for y,_ in pts): continue
        pts.append((z,zb))
_,gen,spec,ext=pickle.load(open(name+'_edges.pkl','rb')); n=len(pts)
def clq(E,V):
    G=nx.Graph(); G.add_nodes_from(V); G.add_edges_from(E); return max((len(c) for c in nx.find_cliques(G)),default=0)
def parse(s):
    t=fmpz_poly([0]); 
    return eval(s.replace('^','**'),{'x':xx})
def SQ(y):                     # a fixed branch of the square root, away from the cut when Re y < 0
    return acb(0,1)*(-y).sqrt() if y.real<0 else y.sqrt()
def val(e,q):
    s=acb(0)
    for ks,v in e.c.items():
        x=v.n(q)/v.d(q)
        for d in ks: x*=SQ(F.RAD[d].n(q))
        s+=x
    return s
def conjs(e):
    ds=sorted(set().union(*e.c.keys())) if e.c else []; out=[e]
    for d in ds: out+= [y.conj(d) for y in out]
    return out[1:]
def zero(e,q,f):
    """proved: e vanishes at q. The norm vanishes there (exact) and every other conjugate is non-zero (ball), or e is rational"""
    if e.z(): return True
    if not val(e,q).contains(0): return False
    if e.norm().n%f!=0: return False
    if any(F.RAD[d].n%f==0 for ks in e.c for d in ks):       # the radical is 0 here: drop those terms
        e=F({ks:v for ks,v in e.c.items() if not any(F.RAD[d].n%f==0 for d in ks)})
        if e.z(): return True
        if e.norm().n%f!=0: return False
    return all(not val(c,q).contains(0) for c in conjs(e))
res=[]
for s in set(spec)|set(ext):
    if clq(gen+spec.get(s,[]),range(n))+ext.get(s,0)<=LIM: continue
    f=parse(s)
    for q in roots(f):
        V=[]
        for u,(z,zb) in enumerate(pts):
            a,b=val(z,q),val(zb,q)
            if not (b-a.conjugate()).contains(0): continue
            if zero(z*zb-rat(I(1)),q,f) or zero(z-zb,q,f): continue
            if any(zero(z-pts[v][0],q,f) for v in V): continue
            V.append(u)
        W={u:(val(pts[u][0],q),val(pts[u][1],q)) for u in V}; PP=[(P[i].n(q)/P[i].d(q),Pb[i].n(q)/Pb[i].d(q)) for i in range(5)]
        d2=lambda a,b:(a[0]-b[0])*(a[1]-b[1]); E=[]
        for u,v in itertools.combinations(V,2):
            if all(any((x-y).contains(0) for x,y in itertools.combinations([d2(W[u],W[v]),d2(W[u],PP[i]),d2(W[u],PP[j]),d2(W[v],PP[i]),d2(W[v],PP[j]),d2(PP[i],PP[j])],2)) for i,j in itertools.combinations(range(5),2)): E.append((u,v))
        c=clq(E,V); res.append((c+ext.get(s,0),c,ext.get(s,0),len(V),round(deg(q),6)))
res.sort(reverse=True); print(name,'refined (sum, clique, further, real points, t):'); [print('  ',r) for r in res]
