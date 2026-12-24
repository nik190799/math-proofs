# Symmetric family {-1,-r,0,r,1}, exact: generic r and every special r, the latter in Q[r]/(f).
# Counts all pairs (u,s), and those off the line, that is with s != u^2 (pairs with s < u^2, which give no real point, are included).
from flint import fmpq_poly as P, fmpq, fmpz_poly
from itertools import combinations
import sympy as sp
def run(ts,f):
    red=(lambda x:x%f); C=lambda c:P([c]); n=len(ts); key=lambda x:tuple(str(c) for c in x.coeffs())
    def inv(x): 
        g,s,t=x.xgcd(f); return (s*(P([1])/g[0])) if False else red(s*P([1/g[0]]))
    ad=lambda i,j:red((ts[j]-ts[i])*(ts[j]-ts[i]))
    tri=[t for t in combinations(range(n),3) if len({key(ad(t[0],t[1])),key(ad(t[1],t[2])),key(ad(t[0],t[2]))})==3]
    at={}
    for t in tri:
        for i in t:
            for a,b in combinations(t,2):
                c=red(ad(a,b)-ts[i]*ts[i]); at[(key(ts[i]),key(c))]=(red(ts[i]*-2),C(1),c)
    for i,j in combinations(range(n),2):
        c=red(ts[i]+ts[j]); at[('ax',key(c))]=(C(2),C(0),c)
    pts={}
    for x,y in combinations(at.values(),2):
        d=red(x[0]*y[1]-x[1]*y[0])
        if d==0: continue
        e=inv(d); u=red((x[2]*y[1]-x[1]*y[2])*e); s=red((x[0]*y[2]-x[2]*y[0])*e); pts[(key(u),key(s))]=(u,s)
    good=[]
    for u,s in pts.values():
        d=[key(red(s-2*u*t+t*t)) for t in ts]
        if all(len({d[a],d[b],d[c],key(ad(a,b)),key(ad(b,c)),key(ad(a,c))})<6 for a,b,c in tri): good.append((u,s))
    for i in range(n): assert not all(i in t for t in tri)
    for i,j in combinations(range(n),2):
        assert not all(any(key(red(ts[a]+ts[b]))==key(red(ts[i]+ts[j])) for a,b in combinations(t,2)) for t in tri)
    return good,[1 for u,s in good if red(s-u*u)!=0]
if __name__=="__main__":
    r=P([0,1]);o=P([1]);ts=[-o,-r,P([0]),r,o];ch=[1-r,o,1+r,2*o,r,2*r]
    A=[(t*-2,o,c*c-t*t) for t in ts for c in ch]+[(2*o,P([0]),c) for c in [P([0]),-1-r,-o,r-1,-r,r,1-r,o,1+r]]
    ds=[c*c-e*e for c,e in combinations(ch,2)]
    for x,y,z in combinations(A,3): ds.append(x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])+x[2]*(y[0]*z[1]-y[1]*z[0]))
    fac={}
    for d in ds:
        if d==0 or d.degree()<1: continue
        for f,_ in d.numer().factor()[1]: fac[str(f)]=f
    R=sp.symbols('r'); good=[]
    for f in fac.values():
        p=sp.Poly([int(c) for c in f.coeffs()][::-1],R)
        if p.count_roots(0,1)-(p.eval(0)==0)-(p.eval(1)==0)>0: good.append(f)
    print("special factors",len(good),"max degree",max(f.degree() for f in good))
    g=P([fmpq(-1000003,3141592),1]); assert all(f(fmpq(1000003,3141592))!=0 for f in good)
    G=run([t%g for t in ts],g); print("generic: all pairs",len(G[0]),"off the line",len(G[1]))
    w=sorted(((len(o),len(k),str(f)) for f in good for k,o in [run([t%P(f) for t in ts],P(f))]),reverse=True)
    print("special r: (pairs off the line, all pairs, factor)"); print(*w[:10],sep="\n")
