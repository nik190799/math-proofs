# Exact refutation of patterns of K_m (m=4,5,6) in the plane, in the squared distances.
# refuted(col, m, big): col = tuple of colours of pairs (combinations order); big=True: the last point is z and
# its distances exceed all the others.  Returns True only if NO m distinct points of the plane realise
# exactly this pattern.  False means 'not refuted'.   Tool: python-flint resultants/factorisation + ball arithmetic.
import itertools as it, functools
from flint import fmpz_mpoly_ctx, Ordering, fmpz_poly, arb, ctx as FC
FC.prec=300
LIM={'deg':60,'terms':3000}
def det3(M):
    a,b,c=M
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def system(col,m):
    pr=list(it.combinations(range(m),2)); k=max(col)+1
    R=fmpz_mpoly_ctx.get([f'x{i}' for i in range(k)],Ordering.lex); X=list(R.gens())
    X[k-1]=R.constant(1)                      # scale
    D=lambda a,b: X[col[pr.index((min(a,b),max(a,b)))]] if a!=b else R.constant(0)
    G=[[D(0,i)+D(0,j)-D(i,j) for j in range(1,m)] for i in range(1,m)]
    T=list(it.combinations(range(m-1),3)); P=[]
    for a in range(len(T)):
        for b in range(a,len(T)):
            P.append(det3([[G[i][j] for j in T[b]] for i in T[a]]))
    H=[]
    for a,b,c in it.combinations(range(m),3):
        x,y,z=D(a,b),D(a,c),D(b,c); H.append(4*x*y-(x+y-z)*(x+y-z))   # 16 area^2 >=0
    return R,X,P,H,k
def solve_all(R,X,P,k):
    """for every variable a finite list of balls containing all its values at solutions, or None"""
    nz=set()
    for i in range(k):
        for j in range(i): 
            f=X[i]-X[j]; nz.add(str(f)); nz.add(str(-f))
    memo={}
    def norm(p):
        """list of irreducible factors that can vanish; [] = never zero; None = identically zero"""
        s=str(p)
        if s in memo: return memo[s]
        if p.is_zero(): r=None
        else:
            r=[]
            for f,_ in p.factor()[1]:
                c=f.coeffs()
                if all(x>0 for x in c) or all(x<0 for x in c): continue
                if str(f) in nz: continue
                r.append(f)
        memo[s]=r; return r
    def proj(Q,vs,tgt):
        """Q list of factor lists; vs variables present; returns list of univariate polys in tgt covering all solutions; None if unknown"""
        F={}
        for q in Q:
            if q is None: continue
            if not q: return []
            F[tuple(sorted(map(str,q)))]=q
        # unit clauses absorb
        un={str(q[0]) for q in F.values() if len(q)==1}
        L=[q for q in F.values() if len(q)==1]+[q for q in F.values() if len(q)>1 and not any(str(f) in un for f in q)]
        if not L: return None
        br=[q for q in L if len(q)>1]
        if br:
            q=min(br,key=len); out=[]; rest=[p for p in L if p is not q]
            for f in q:
                r=proj(rest+[[f]],vs,tgt)
                if r is None: return None
                out+=r
            return out
        L=[q[0] for q in L]
        U=[f for f in L if all(e==0 for j,e in enumerate(f.degrees()) if j!=tgt)]
        if U: return U[:1]
        used=[v for v in vs if v!=tgt and any(f.degrees()[v]>0 for f in L)]
        if not used or len(L)<2: return None
        best=None
        for v in used:
            w=[f for f in L if f.degrees()[v]>0]
            if len(w)<2: continue
            h=min(w,key=lambda f:(f.degrees()[v],len(f)))
            c=(h.degrees()[v],max(f.degrees()[v] for f in w),len(h))
            if best is None or c<best[0]: best=(c,v,h)
        if best is None: return None
        _,v,h=best; N=[]
        for f in L:
            if f is h or f==h: continue
            if f.degrees()[v]==0: N.append([f]); continue
            if h.total_degree()*f.total_degree()>LIM['deg'] : continue
            N.append(norm(h.resultant(f,f'x{v}')))
        return proj(N,[u for u in vs if u!=v],tgt)
    Q=[norm(p) for p in P]
    if any(q==[] for q in Q if q is not None): return 'none'
    cand=[]
    for t in range(k-1):
        r=proj(Q,list(range(k-1)),t)
        if r is None: return None
        if r==[]: return 'none'
        S=[]
        for f in {str(g):g for g in r}.values():
            d=f.degrees()[t]; co=[0]*(d+1)
            for m,c in f.to_dict().items(): co[m[t]]=c
            for z,_ in fmpz_poly(co).complex_roots():
                if z.imag==0 and not (z.real<0): S.append(z.real)
        if not S: return 'none'
        cand.append(S)
    return cand
def ev(p,v):
    s=arb(0)
    for m,c in p.to_dict().items():
        t=arb(c)
        for e,x in zip(m,v):
            if e: t*=x**int(e)
        s+=t
    return s
def survivors(col,m,big):
    """None = unknown (maybe a family); else list of surviving ball points (empty = refuted)"""
    R,X,P,H,k=system(col,m)
    if k>5: return None
    if k==1: return [] if m>3 else None
    c=solve_all(R,X,P,k)
    if c=='none': return []
    if c is None: return None
    n=1
    for s in c: n*=len(s)
    if n>200000: return None
    pr=list(it.combinations(range(m),2))
    zc={col[i] for i,e in enumerate(pr) if big and m-1 in e}; oc={col[i] for i,e in enumerate(pr) if big and m-1 not in e}
    out=[]
    for v in it.product(*c):
        v=list(v)+[arb(1)]
        if any(x<y for x in (v[i] for i in zc) for y in (v[i] for i in oc)): continue
        if any(not ev(p,v).contains(0) for p in P): continue
        if any(ev(h,v)<0 for h in H): continue
        out.append(v)
    return out
@functools.lru_cache(None)
def refuted(col,m,big):
    s=survivors(col,m,big); return s is not None and not s
def relabel(v):
    d={}; return tuple(d.setdefault(x,len(d)) for x in v)
PERM={}
def perms(m,big):
    if (m,big) not in PERM:
        pr=list(it.combinations(range(m),2)); ix={e:i for i,e in enumerate(pr)}; L=[]
        for f in it.permutations(range(m-1 if big else m)):
            f=f+((m-1,) if big else ())
            L.append((f,[ix[min(f[a],f[b]),max(f[a],f[b])] for a,b in pr]))
        PERM[m,big]=L
    return PERM[m,big]
@functools.lru_cache(None)
def canon(col,m,big):
    return min(relabel([col[i] for i in ix]) for _,ix in perms(m,big))
