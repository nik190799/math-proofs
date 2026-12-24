# All mirror shapes {0,+-a,+-b} (0<b<a<180) with two independent coincidences (chords/bisectors): isolated, angles k*360/n. Exact zero tests mod Phi_n.
import sys; sys.argv=['x','AP']
import lines as L
from lines import *
from fractions import Fraction as Fr
from math import lcm, gcd
fctx.prec=400
def linear():                                      # all coincidences i*a+j*b = 0 mod 360 off the generic pattern
    XX=[(-1,0),(0,-1),(0,0),(0,1),(1,0)]; s=lambda u,v:(u[0]-v[0],u[1]-v[1]); p=lambda u,v:(u[0]+v[0],u[1]+v[1])
    G={s(u,v) for u in XX for v in XX if u!=v}; eq=set()
    for g in G:
        for h in G: eq|={s(g,h),p(g,h)}
    S={p(u,v) for u,v in itertools.combinations(XX,2)}
    for g in S:
        for h in S: eq.add(s(g,h))
    eq|=G; eq.discard((0,0)); return eq
def lines2():
    """lines i a + j b = 360 k meeting the open range, as (i,j,k) primitive"""
    o=set()
    for i,j in linear():
        for k in range(-12,13):
            v=[i*x+j*y-2*k for x,y in ((0,0),(1,0),(1,1))]   # units 180: vertices of the range triangle
            if min(v)<0<max(v):
                g=gcd(gcd(i,j),k); t=(i//g,j//g,k//g); t=max(t,tuple(-x for x in t)); o.add(t)
    return sorted(o)
LN=lines2(); print(len(LN),'coincidence lines in the open range (i a + j b = 360 k):',LN)
sh=set()
for (i,j,k),(l,m,n) in itertools.combinations(LN,2):
    d=i*m-j*l
    if d==0: continue
    a,b=Fr(360*(k*m-j*n),d),Fr(360*(i*n-k*l),d)
    if 0<b<a<180: sh.add((a,b))
print(len(sh),'isolated shapes')
def SQ(y):                     # a fixed branch of the square root, away from the cut when Re y < 0
    return acb(0,1)*(-y).sqrt() if y.real<0 else y.sqrt()
def val(e,q):
    s=acb(0)
    for ks,v in e.c.items():
        dd=v.d(q); assert not dd.contains(0); x=v.n(q)/dd
        for d in ks: x*=SQ(F.RAD[d].n(q))
        s+=x
    return s
def conjs(e):
    ds=sorted(set().union(*e.c.keys())) if e.c else []; out=[e]
    for d in ds: out+=[y.conj(d) for y in out]
    return out[1:]
def zero(e,q,f):
    if e.z(): return True
    if not val(e,q).contains(0): return False
    if any(F.RAD[d].n%f==0 for ks in e.c for d in ks): e=F({ks:v for ks,v in e.c.items() if not any(F.RAD[d].n%f==0 for d in ks)})
    if e.z(): return True
    if e.norm().n%f!=0: return False
    return all(not val(c,q).contains(0) for c in conjs(e))
def zero2(e,q,f):
    # exact test of e = u + v sqrt(d) = 0 at q (a root of the cyclotomic f); None if e has two radicals
    if e.z(): return True
    ks=[k for k in e.c if k]
    if len(ks)>1: return zero(e,q,f)
    u=e.c.get(E0,R(fmpz_poly([0])))
    if not ks: return u.n%f==0
    k=ks[0]; v=e.c[k]; d=F.RAD[next(iter(k))]
    w=u*u-v*v*d
    if w.n%f!=0: return False
    if u.n%f==0: return True                   # then v^2 d = 0 too, so v sqrt d = 0
    a=val(rat(u),q); b=val(F({k:v}),q)
    return (a+b).contains(0) and not (a-b).contains(0)
def clq(E,V):
    G=nx.Graph(); G.add_nodes_from(V); G.add_edges_from(E); return max((len(c) for c in nx.find_cliques(G)),default=0)
from brute import brute
worst=[]
for a,b in sorted(sh):
    n=lcm((a/360).denominator,(b/360).denominator); A,B=int(a/360*n),int(b/360*n); X=[(-A,0),(-B,0),(0,0),(B,0),(A,0)]
    phi=fmpz_poly.cyclotomic(n); q=acb(0,2*arb.pi()/n).exp()
    L.X=X; L.P=P=[mono(e) for e in X]; L.Pb=Pb=[mono(neg(e)) for e in X]
    lab=lambda i,j:(min((X[i][0]-X[j][0])%n,(X[j][0]-X[i][0])%n),0)
    T,S=systems(X,lab,lambda i,j:((X[i][0]+X[j][0])%n,0))
    if not T: print(float(a),float(b),'no scalene triple (regular pentagon)'); continue
    cand=[]; free=[]
    for key,ps,ch in S:
        c=([('L',key)] if key is not None else [])+[('C',)+y for y in ch]
        if len(c)==1: free.append(c[0]); continue
        base=None; Rr=[row(y) for y in c]
        for tr in itertools.combinations(range(len(c)),3):
            if det3([Rr[u][:3] for u in tr])%phi!=0: base=tr; break
        if base is None:
            ok=[(u,v) for u,v in itertools.combinations(range(len(c)),2) if any((Rr[u][x]*Rr[v][y]-Rr[u][y]*Rr[v][x])%phi!=0 for x,y in((0,1),(0,2),(1,2)))]
            assert ok; u,v=ok[0]; cand+=points([c[u],c[v]]); continue
        M=[Rr[u] for u in base]; D=det3([r[:3] for r in M]); s=[]
        for k in range(3): s.append(det3([[r[3] if t==k else r[t] for t in range(3)] for r in M]))
        V,w,wb=s; es=[w*wb-V*D]+[r[0]*V+r[1]*w+r[2]*wb-r[3]*D for r in Rr]
        if any(e%phi!=0 for e in es): continue
        w,wb,D=w%phi,wb%phi,D%phi; cand.append((rat(R(w,D)),rat(R(wb,D))))
    pts=[]; seen=0
    for z,zb in cand:
        x,y=val(z,q),val(zb,q)
        if not (y-x.conjugate()).contains(0): continue
        if zero2(z,q,phi) or zero2(z*zb-rat(I(1)),q,phi) or zero2(z-zb,q,phi): continue
        if any((x-v[2]).contains(0) and zero2(z-v[0],q,phi) for v in pts): continue
        pts.append((z,zb,x,y))
    PP=[(P[i].n(q)/P[i].d(q),Pb[i].n(q)/Pb[i].d(q)) for i in range(5)]; d2=lambda a,b:(a[0]-b[0])*(a[1]-b[1]); E=[]
    def serves(v):          # keep v unless a scalene triple is certified unserved (ball arithmetic)
        for t in T:
            D=[d2(v[2:],PP[i]) for i in t]+[d2(PP[i],PP[j]) for i,j in itertools.combinations(t,2)]
            if not any((x-y).contains(0) for x,y in itertools.combinations(D,2)): return False
        return True
    pts=[v for v in pts if serves(v)]
    dist=[[d2(v[2:],p) for p in PP] for v in pts]
    for u,v in itertools.combinations(range(len(pts)),2):
        zz=d2(pts[u][2:],pts[v][2:])
        if all(any((x-y).contains(0) for x,y in itertools.combinations([zz,dist[u][i],dist[u][j],dist[v][i],dist[v][j],d2(PP[i],PP[j])],2)) for i,j in itertools.combinations(range(5),2)): E.append((u,v))
    c=clq(E,range(len(pts))); worst.append((c,len(pts),str(a),str(b),n,free,brute([0,float(a),-float(a),float(b),-float(b)])))
worst.sort(key=lambda t:(bool(t[5]),t[0]),reverse=True)
print('(clique, points, a, b, n, free conditions, float check (points, clique))')
for w in worst: print('  ',w)
