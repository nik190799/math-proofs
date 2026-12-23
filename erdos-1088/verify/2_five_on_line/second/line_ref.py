# points z=(u,+-h) off a line carrying T; all conditions linear in (u,s), s=u^2+h^2. Coefs in Z[r], arithmetic mod f (exact).
import itertools as I, sys, time
from flint import fmpq_poly as Q, fmpz_poly as Z, arb, acb, ctx, fmpq
ctx.prec=300
r=Q([0,1]); one=Q([1])
class F:
    def __init__(s,f=None): s.f=Q(f) if f is not None else None
    def red(s,a): return a if s.f is None else a% s.f
    def z(s,a): return s.red(a)==0
def conds(K,T):
    """distinct condition rows (a,b,c): a u+b s=c and map"""
    dist=[]  # classes of distances (squared compare; all given as polys up to sign)
    n=len(T); D={}
    for i,j in I.combinations(range(n),2):
        d=K.red((T[i]-T[j])**2)
        for m,e in enumerate(dist):
            if K.z(d-e): D[i,j]=m;break
        else: D[i,j]=len(dist); dist.append(d)
    rows=[];idx={}
    def add(key,row):
        row=tuple(K.red(x) for x in row)
        for m,e in enumerate(rows):
            if row==e: idx[key]=m; return      # rows are normalised (a=1,b=0) or b=1, so equal iff same line
        idx[key]=len(rows); rows.append(row)
    half=Q([fmpq(1,2)])
    for i,j in I.combinations(range(n),2): add(('b',i,j),(one,Q(0),(T[i]+T[j])*half))
    for i in range(n):
        for m,e in enumerate(dist): add(('c',i,m),(-2*T[i],one,e-T[i]**2))
    tr=[]
    for t in I.combinations(range(n),3):
        i,j,k=t; ds={D[i,j],D[j,k],D[i,k]}
        if len(ds)<3: continue
        tr.append(frozenset([idx['b',i,j],idx['b',j,k],idx['b',i,k]]+[idx['c',p,m] for p in t for m in ds]))
    return rows,tr
def points(K,T,drop=None):
    rows,tr=conds(K,T)
    if drop: tr=drop(tr)
    for c in range(len(rows)):
        assert not all(c in t for t in tr), ("single condition suffices",K.f,rows[c])
    t0=tr[0]; out=[]
    done=set()
    for c1 in t0:
        for c2 in range(len(rows)):
            if c1==c2 or not any(c2 in t and c1 not in t for t in tr): continue
            a,b=rows[c1],rows[c2]
            X=K.red(a[2]*b[1]-b[2]*a[1]);Y=K.red(a[0]*b[2]-b[0]*a[2]);W=K.red(a[0]*b[1]-b[0]*a[1])
            if W==0: continue  # distinct parallel lines
            inc=frozenset(m for m,e in enumerate(rows) if K.z(e[0]*X+e[1]*Y-e[2]*W))
            if inc in done: continue       # >=2 distinct nonparallel lines: incidence set determines the point
            done.add(inc)
            if all(inc&t for t in tr): out.append((X,Y,W))
    return out,rows,tr
def ev(p,x):
    v=arb(0)
    for c in reversed(p.coeffs()): v=v*x+arb(c)
    return v
def real(pts,x):
    """keep unless h^2<=0 is certain (0 kept => on the line; dropped only if certified <0)"""
    n=0
    for X,Y,W in pts:
        w=ev(W,x); u=ev(X,x)/w; s=ev(Y,x)/w
        if not (s-u*u<0): n+=1
    return n
def sym(): return [Q([-1]),-r,Q(0),r,one]
if __name__=="__main__":
    print("rigid shapes: (u,s) pairs, pairs with h^2>=0")
    for T in [(0,1,2,3,4),(0,2,3,4,6),(0,1,2,3,5),(0,1,2,3,6),(0,1,2,4,5),(0,1,2,4,7),(0,2,4,5,8),(0,1,2,3,4,5)]:
        P,_,_=points(F(),[Q([t]) for t in T])
        print(T,len(P),real(P,arb(0)), [ (str(X/W[0]),str(Y/W[0]-(X/W[0])**2)) for X,Y,W in P] if len(P)<9 or T==(0,1,2,3,4) else '')
    # symmetric family. generic = Q(r) itself (no reduction)
    t0=time.time()
    P,rows,tr=points(F(),sym()); print("generic r:",len(P),"rows",len(rows),"triples",len(tr))
    # special r: any 3x3 det, 2x2 minor, or coincidence of distances
    pol=set()
    def fac(p):
        if p==0 or p.degree()<1: return
        for g,_ in Z([int(c) for c in (p*p.denom()).coeffs()]).factor()[1]:
            if g.degree()>=1: pol.add(tuple(int(c) for c in g.coeffs()))
    T=sym(); ds=[(a-b)**2 for a,b in I.combinations(T,2)]
    for a,b in I.combinations(ds,2): fac(a-b)
    for a,b in I.combinations(rows,2):
        for i,j in((0,1),(0,2),(1,2)): fac(a[i]*b[j]-a[j]*b[i])
    for a,b,c in I.combinations(rows,3):
        fac(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))
    sp=[]
    for g in pol:
        rt=[z.real for z,_ in Z(list(g)).complex_roots() if z.imag.contains(0)]
        rt=[x for x in rt if not(x<=0) and not(x>=1)]
        if rt: sp.append((g,rt))
    print("columns: real off-line pairs, all off-line pairs, all pairs, factor, roots")
    print("factors",len(pol),"with a root in (0,1):",len(sp),"max degree",max(len(g)-1 for g,_ in sp))
    res=[]
    for g,rt in sp:
        P,_,_=points(F(list(g)),sym())
        off=[p for p in P if not F(list(g)).z(p[1]*p[2]-p[0]**2)]
        res.append((max(real(off,x) for x in rt),len(off),len(P),g,[round(float(x),6) for x in rt]))
    res.sort(reverse=True)
    for x in res[:14]: print(x)
    # generic realness at interval samples
    cuts=sorted([0]+[float(x) for _,rt in sp for x in rt]+[1])
    P,_,_=points(F(),sym()); P=[p for p in P if p[1]*p[2]!=p[0]**2]
    print("max real generic:",max(real(P,arb((a+b)/2)) for a,b in zip(cuts,cuts[1:]) if b>a), "time",time.time()-t0)
