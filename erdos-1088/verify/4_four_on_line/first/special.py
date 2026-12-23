# Exact V(t0) at every special t0 (root of a listed irreducible f in (0,1)); arithmetic in Q[x]/f.
import itertools, sys, collections
import numpy as np, networkx as nx
from flint import arb, fmpq, fmpz_poly as Z, ctx
from names import FAM, family, solve
ctx.prec=300
def roots01(p):
    out=[]
    for r,_ in p.complex_roots():
        if not r.imag.contains(0): continue
        x=r.real
        if x>0 and x<1: out.append(x)
        elif x<0 or x>1: pass
        else: assert p(0)==0 or p(1)==0, p     # exactly an end point
    return out
def graph(P,Zs,tol=1e-9):
    """P floats, Zs list of (u,s,h) doubles correctly rounded from certified balls. Over-inclusive compat matrix."""
    n=len(Zs); a=np.array(Zs,float).reshape(-1,3); u,s,h=a.T; p=np.array(P)
    dz=s[:,None]-2*u[:,None]*p+p*p
    zz=s[:,None]+s[None]-2*u[:,None]*u[None]-2*h[:,None]*h[None]
    T=tol*(1+s[:,None]+s[None]); ok=np.ones((n,n),bool)
    for i,j in itertools.combinations(range(4),2):
        A,B,C,D,E=dz[:,None,i],dz[:,None,j],dz[None,:,i],dz[None,:,j],(p[i]-p[j])**2
        o=abs(A-B)<T
        for x,y in ((A,C),(A,D),(B,C),(B,D),(C,D),(A,E),(B,E),(C,E),(D,E),(zz,A),(zz,B),(zz,C),(zz,D),(zz,E)): o=o|(abs(x-y)<T)
        ok&=o
    np.fill_diagonal(ok,False); return ok
def clique(ok):
    if len(ok)==0: return []
    return max(nx.find_cliques(nx.from_numpy_array(ok)),key=len)
def Vexact(fam,f):
    P=FAM[fam]; z=lambda p:p%f==0 if f.degree()>0 else False
    ds=lambda i,j:(P[i]-P[j])**2
    def zero(p): # p in Z[x] zero mod f (f primitive irreducible): pseudo-division over Q
        from flint import fmpq_poly as Q
        return Q(p)%Q(f)==0
    T=[c for c in itertools.combinations(range(4),3) if not any(zero(ds(*a)-ds(*b)) for a,b in itertools.combinations(list(itertools.combinations(c,2)),2))]
    atoms=[]
    o=Z([1]); n0=Z([0])
    for k,c in enumerate(T):
        for i,j in itertools.combinations(c,2):
            cand=[(n0,2*o,P[i]+P[j])]+[(o,-2*P[l],ds(i,j)-P[l]**2) for l in c]
            for a in cand:
                for b in atoms:
                    if all(zero(x-y) for x,y in zip(a,b[0])): b[1].add(k); break
                else: atoms.append((a,{k}))
    full=set(range(len(T)))
    curves=[a for a in atoms if a[1]>=full]
    out=[]; 
    for a,b in itertools.combinations([a for a in atoms if not a[1]>=full],2):
        U,S,D=solve(a[0],b[0])
        if zero(D): continue
        H=S*D-U*U
        if zero(H): continue
        if any(zero(c[0][0]*S+c[0][1]*U-c[0][2]*D) for c in curves): continue     # on the free axis: counted by the line cap
        got=a[1]|b[1]
        if got<full:
            for c in atoms:
                if zero(c[0][0]*S+c[0][1]*U-c[0][2]*D): got=got|c[1]
        if not got>=full: continue
        if any(zero(U*q[2]-q[0]*D) and zero(S*q[2]-q[1]*D) for q in out): continue
        out.append((U,S,D))
    return curves,out
def numeric(V,r):
    Zs=[]
    for U,S,D in V:
        d=D(r); u=U(r)/d; s=S(r)/d; H=s-u*u
        assert not H.contains(0)
        if H<0: continue
        h=float(H.sqrt().mid())
        Zs+=[(float(u.mid()),float(s.mid()),h),(float(u.mid()),float(s.mid()),-h)]
    return Zs
def allspecial(fam):
    need,A,cu,N,sp=family(FAM[fam]); F={k:v[0] for k,v in sp.items()}
    for q,_ in N:
        for g in (q[1]*q[2]-q[0]**2,q[2]):
            if g!=0:
                for f,_ in g.factor()[1]:
                    if f.degree()>0: F[str(f)]=f
    return N,cu,F
if __name__=='__main__':
    for fam in 'BA':
        N,cu,F=allspecial(fam); res=[]
        for k,f in F.items():
            R=roots01(f)
            if not R: continue
            if fam=='B' and str(f)==str(Z([-1,2])): continue
            c,V=Vexact(fam,f)
            for r in R:
                Zs=numeric(V,r); q=clique(graph([float(p(r).mid()) for p in FAM[fam]],Zs)); res.append((len(q),len(Zs),round(float(r.mid()),9),k,len(c)))
        print(fam,'special polys',len(F),'roots in range',len(res),'max',sorted(res,reverse=True)[:6]); print('  values with a free curve',[r for r in res if r[4]][:3],sum(1 for r in res if r[4]))
        print('  hist clique',sorted(collections.Counter(r[0] for r in res).items()))
