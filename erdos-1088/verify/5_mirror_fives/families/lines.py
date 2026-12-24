# Exact count for the one-parameter mirror families AP, T3, PI (integer polynomials in q = e^{it}), 0 < t < 180, off the torsion values.
# N(t) <= (largest clique of pairwise compatible two-condition points at t) + (points from the other systems at t)
import sys, itertools, collections, math, time, pickle
from fractions import Fraction as Fr
from flint import fmpz_poly, acb, arb, ctx as fctx
import networkx as nx
from fam import *
fctx.prec=600
name=sys.argv[1]; X=FAM[name]; one=fmpz_poly([1]); zero=fmpz_poly([0]); xx=fmpz_poly([0,1])
class R:                                            # element of Q(q)
    __slots__='n','d'
    def __init__(s,n,d=one):
        if n==0: s.n,s.d=zero,one; return
        g=n.gcd(d); n,d=n//g,d//g
        if d[d.degree()]<0: n,d=-n,-d
        s.n,s.d=n,d
    def __add__(a,b): return R(a.n*b.d+b.n*a.d,a.d*b.d)
    def __sub__(a,b): return R(a.n*b.d-b.n*a.d,a.d*b.d)
    def __mul__(a,b): return R(a.n*b.n,a.d*b.d)
    def __truediv__(a,b): return R(a.n*b.d,a.d*b.n)
    def __neg__(a): return R(-a.n,a.d)
    def z(a): return a.n==0
I=lambda k:R(fmpz_poly([k])); 
def mono(e):                                       # e=(m,c), c in {0,3}
    m,c=e; assert c in(0,3); s=-1 if c else 1
    return R(s*xx**m) if m>=0 else R(fmpz_poly([s]),xx**(-m))
def ch2(g): return I(2)-mono(g)-mono(neg(g))       # squared chord
class F:                                           # element of Q(q)(sqrt d: d in keys); dict frozenset(d strings)->R
    RAD={}
    def __init__(s,c): s.c={k:v for k,v in c.items() if not v.z()}
    def __add__(a,b):
        c=dict(a.c)
        for k,v in b.c.items(): c[k]=c[k]+v if k in c else v
        return F(c)
    def __neg__(a): return F({k:-v for k,v in a.c.items()})
    def __sub__(a,b): return a+(-b)
    def __mul__(a,b):
        c={}
        for k,v in a.c.items():
            for l,w in b.c.items():
                x=v*w
                for d in k&l: x=x*F.RAD[d]
                m=k^l; c[m]=c[m]+x if m in c else x
        return F(c)
    def z(a): return not a.c
    def conj(a,d): return F({k:(-v if d in k else v) for k,v in a.c.items()})
    def norm(a):
        while True:
            ds=set().union(*a.c.keys()) if a.c else set()
            if not ds: return a.c.get(frozenset(),R(zero))
            a=a*a.conj(next(iter(ds)))
E0=frozenset(); rat=lambda r:F({E0:r})
def sqrtR(delta):                                  # sqrt(delta) as F element: k*sqrt(d), d squarefree integer polynomial
    p=delta.n*delta.d; c,L=p.factor(); c=int(c); d=1; k=1
    for f in range(2,1000):
        while c%(f*f)==0: c//=f*f; k*=f
    d=fmpz_poly([c]); K=fmpz_poly([k])
    for f,e in L: K*=f**(e//2); d*=f**(e%2)
    if d==one: return rat(R(K,delta.d))
    F.RAD[str(d)]=R(d); return F({frozenset([str(d)]):R(K,delta.d)})
P=[mono(e) for e in X]; Pb=[mono(neg(e)) for e in X]
def points(conds):                                 # two independent conditions -> [(z,zbar)]
    if conds[0][0]=='L':
        e=mono(conds[0][1]); _,i,g=conds[1]; a,ab=P[i],Pb[i]
        s=ab+a/e; sq=sqrtR(s*s-I(4)*(I(1)-ch2(g))/e); h=e/I(2)
        return [(z,z*rat(I(1)/e)) for z in (rat(h)*(rat(s)+q) for q in (sq,-sq))]
    (_,i,g),(_,j,h)=conds; a,b,ab,bb=P[i],P[j],Pb[i],Pb[j]; L=(b-a)*(bb-ab); g2,h2=ch2(g),ch2(h)
    al=(L+g2-h2)/(I(2)*L); sq=sqrtR(al*al-g2/L)
    return [(rat(a)+rat(b-a)*(rat(al)+q),rat(ab)+rat(bb-ab)*(rat(al)-q)) for q in (sq,-sq)]
# linear rows in (V,w,wb), V=|z|^2, polynomials
def row(c):
    if c[0]=='L': r=[R(zero),I(-1),mono(c[1]),R(zero)]
    else: r=[I(1),-Pb[c[1]],-P[c[1]],ch2(c[2])-I(1)]
    m=one
    for y in r: m=m*(y.d//m.gcd(y.d))
    return [(y.n*(m//y.d)) for y in r]
def det3(M): return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
def solve(Rr):
    M=[r[:3] for r in Rr]; b=[r[3] for r in Rr]; D=det3(M); s=[]
    for k in range(3):
        N=[list(m) for m in M]
        for t in range(3): N[t][k]=b[t]
        s.append(det3(N))
    g=D
    for y in s: g=g.gcd(y)
    return D//g,[y//g for y in s]
RT={}; PO={}
TORS=set()
def torsion():
    G=[nrm(sub(X[i],X[j])) for i,j in itertools.combinations(range(5),2)]; eq=set(G)
    for a,b in itertools.combinations(sorted(set(G)),2): eq|={sub(a,b),add(a,b)}
    L=sorted({add(X[i],X[j]) for i,j in itertools.combinations(range(5),2)})
    for a,b in itertools.combinations(L,2): eq.add(sub(a,b))
    bad=set()
    for m,c in eq:
        if m:
            p=mono((m,c)).n-mono((m,c)).d
            for f,_ in p.factor()[1]: bad.add(str(f))
    return bad
TORS=torsion()
def roots(p):                                      # roots e^{it}, 0<t<180, unless torsion
    k=str(p)
    if k not in RT:
        PO[k]=p; RT[k]=[]
        if k not in TORS:
            for r,_ in p.complex_roots():
                if (abs(r)-1).contains(0) and r.imag>0: RT[k].append(r)
                elif (abs(r)-1).contains(0): assert r.imag==0 or r.imag<0
    return RT[k]
deg=lambda r: math.degrees(math.atan2(float(r.imag.mid()),float(r.real.mid())))
if __name__=='__main__':
    t0=time.time(); T,S=systems(X); two=[]; at=collections.defaultdict(list); info=collections.Counter()
    for L,ps,ch in S:
        c=([('L',L)] if L is not None else [])+[('C',)+y for y in ch]
        if len(c)==2: two.append(c); info['two']+=1; continue
        Rr=[row(y) for y in c]; base=None
        for tr in itertools.combinations(range(len(c)),3):
            if det3([Rr[u][:3] for u in tr])!=0: base=tr; break
        if base is None: info['rank 2 with >=3 conditions']+=1; two.append(c[:2]); continue
        D,(V,w,wb)=solve([Rr[u] for u in base])
        for f,_ in D.factor()[1]: assert not roots(f),('D=0 inside',c,f)
        G=w*wb-V*D
        for u in range(len(c)):
            if u not in base: r=Rr[u]; G=G.gcd(r[0]*V+r[1]*w+r[2]*wb-r[3]*D)
        if G==0:
            assert V==D or w==wb,('identical',c); info['identical on circle/axis']+=1; continue
        info['isolated']+=1
        for f,_ in G.factor()[1]:
            if roots(f): at[str(f)].append((V,w,wb,D))
    ext={}
    for k,v in at.items():
        f=PO[k]; o=[]
        for V,w,wb,D in v:
            if (V-D)%f==0 or (w-wb)%f==0: continue
            if not any((w*y[1]-y[0]*D)%f==0 for y in o): o.append((w,D))
        ext[k]=len(o)
    print(name,'scalene',len(T),'systems',len(S),dict(info)); 
    print('special factors from >=3 conditions:',len(ext),'points per factor',sorted(collections.Counter(ext.values()).items()))
    pts=[]
    for c in two:
        for z,zb in points(c):
            if (z*zb-rat(I(1))).z() or (z-zb).z() or z.z(): continue
            if any((z-y).z() for y,_ in pts): continue
            pts.append((z,zb))
    print('two-condition points, distinct, off circle and axis:',len(pts),'(real or not) radicals',len(F.RAD),round(time.time()-t0),'s')
    pickle.dump((two,ext),open(name+'.pkl','wb'))
    dP=[[(z-rat(P[i]))*(zb-rat(Pb[i])) for i in range(5)] for z,zb in pts]
    CH={(i,j):rat(ch2(sub(X[i],X[j]))) for i,j in itertools.combinations(range(5),2)}
    FS={}
    def facs(e):                                   # None: identically zero; else set of irreducible factors having roots in range
        if e.z(): return None
        k=e.norm().n; s=str(k); assert k!=0   # a nonzero element must have nonzero norm (independent radicals)
        if s not in FS: FS[s]=frozenset(str(f) for f,_ in k.factor()[1] if roots(f))
        return FS[s]
    memo={}
    def eq1(u,A,B,key):                            # equalities inside z_u and P
        k=(u,)+key
        if k not in memo: memo[k]=facs(A-B)
        return memo[k]
    n=len(pts); gen=[]; spec=collections.defaultdict(list)
    print('real sampling'); 
    # reality: at a ball for q, is point u possibly real?
    def val(e,q):
        s=acb(0)
        for ks,v in e.c.items():
            x=v.n(q)/v.d(q)
            for d in ks: x*=F.RAD[d].n(q).sqrt()
            s+=x
        return s
    def self_(u):
        """z_u itself must satisfy all triples (it does); returns nothing"""
    for u in range(n):
        for v in range(u+1,n):
            zz=(pts[u][0]-pts[v][0])*(pts[u][1]-pts[v][1]); common=None; Z={}
            def zf(tag,B):
                if tag not in Z: Z[tag]=facs(zz-B)
                return Z[tag]
            for i,j in itertools.combinations(range(5),2):
                a,b,c,d,e=dP[u][i],dP[u][j],dP[v][i],dP[v][j],CH[i,j]; g=nrm(sub(X[i],X[j])); acc=set(); idn=False
                tests=[lambda:eq1(u,a,b,(i,j)),lambda:eq1(v,c,d,(i,j)),lambda:eq1(u,a,e,(i,g)),lambda:eq1(u,b,e,(j,g)),lambda:eq1(v,c,e,(i,g)),lambda:eq1(v,d,e,(j,g)),
                       lambda:facs(a-c),lambda:facs(a-d),lambda:facs(b-c),lambda:facs(b-d),
                       lambda:zf((u,i),a),lambda:zf((u,j),b),lambda:zf((v,i),c),lambda:zf((v,j),d),lambda:zf(g,e)]
                for t in tests:
                    r=t()
                    if r is None: idn=True; break
                    acc|=r
                if idn: continue
                common=acc if common is None else common&acc
                if not common: break
            if common is None: gen.append((u,v))
            else:
                for f in common: spec[f].append((u,v))
        if u%10==0: print(' ',u,n,len(gen),len(spec),round(time.time()-t0),'s',flush=True)
    pickle.dump((pts and [({k:(str(x.n),str(x.d)) for k,x in z.c.items()}) for z,_ in pts],gen,dict(spec),ext),open(name+'_edges.pkl','wb'))
    def clq(E,V=range(n)):
        G=nx.Graph(); G.add_nodes_from(V); G.add_edges_from(e for e in E if e[0] in G and e[1] in G); return max((len(c) for c in nx.find_cliques(G)),default=0)
    print('generic clique (no reality test):',clq(gen))
    res=[]
    for f in set(spec)|set(ext):
        q=clq(gen+spec.get(f,[])); res.append((q+ext.get(f,0),q,ext.get(f,0),[round(deg(r),5) for r in roots(PO[f])],f[:70]))
    res.sort(reverse=True); print('special factors',len(res),'MAX (clique + further, clique, further, t):')
    for r in res[:25]: print('  ',r)
    print(round(time.time()-t0),'s')
