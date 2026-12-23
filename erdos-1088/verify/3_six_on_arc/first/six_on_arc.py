# S contains p_k=e^{ik t}, k=0..n-1 (shape given), total span < pi. Count every other possible point z != centre, for EVERY t.
# Unknown (U,w,wb), U=|z|^2+1: each trap condition is linear with coefficients in Z[q,1/q], q=e^{it}; three conditions meet on the curve U=1+w*wb iff P(q)=0.
import sys,time
from flint import fmpz_poly as P, acb, arb, ctx
from itertools import combinations
ctx.prec=2000
T=tuple(int(x) for x in sys.argv[1].split(',')); n=len(T); L=T[-1]
pi=arb.pi()
tri=[t for t in combinations(range(n),3) if T[t[1]]-T[t[0]]!=T[t[2]]-T[t[1]]]
av=[sorted({abs(T[a]-T[b]) for t in tri if i in t for a,b in combinations(t,2)}) for i in range(n)]
at=[('c',i,m) for i in range(n) for m in av[i]]+[('x',s,0) for s in sorted({T[i]+T[j] for i,j in combinations(range(n),2)})]
def mono(e): return P([0]*e+[1])
def row(a):
    if a[0]=='c':
        t,m=T[a[1]],a[2]; return (mono(t+L),-mono(L),-mono(2*t+L),2*mono(t+L)-mono(t+L+m)-mono(t+L-m))
    return (P([0]),P([1]),-mono(a[1]),P([0]))
rows=[row(a) for a in at]
def det(x,y,z,c): 
    a,b,d=c; return x[a]*(y[b]*z[d]-y[d]*z[b])-x[b]*(y[a]*z[d]-y[d]*z[a])+x[d]*(y[a]*z[b]-y[b]*z[a])
def inrange(f):
    out=[]
    if f.degree()<1: return out
    for r,_ in f.complex_roots():
        r=acb(r)
        if (abs(r)-1).contains(0) and r.imag>0:
            th=r.log().imag
            if not (th*L-pi)>=0: out.append(r)   # span<pi (or undecided)
    return out
t0=time.time(); special={}; ident=[]; cache={}
for k in combinations(range(len(at)),3):
    A=[at[i] for i in k]
    cs=[a[1] for a in A if a[0]=='c']
    if len(set(cs))<len(cs) or len(cs)<2: continue   # two radii at one centre: impossible; two axes: centre
    x,y,z=[rows[i] for i in k]
    D=det(x,y,z,(0,1,2)); D1=det(x,y,z,(3,1,2)); D2=det(x,y,z,(0,3,2)); D3=det(x,y,z,(0,1,3))
    Q=D2*D3-(D1-D)*D
    if Q==0:
        ident.append(k); 
        for f,_ in D.factor()[1]:   # singular triple: q where D=0
            special.setdefault(str(f),(f,set()))[1].add(k)
        continue
    for f,_ in Q.factor()[1]: special.setdefault(str(f),(f,set()))[1].add(k)
sp=[(f,ks,inrange(f)) for f,ks in special.values()]; sp=[s for s in sp if s[2]]
print("shape",T,"identities",len(ident),"special factors with a root in range",len(sp),"time %.0f"%(time.time()-t0),flush=True)
one=acb(1); TH=arb(10)**(-500)
def close(a,b): return (a-b).contains(0) or bool(abs(acb((a-b).mid()))<TH)
def ok(z,q):  # z=(U,w,wb)
    dist=[z[0]-z[1]*q**(-t)-z[2]*q**t for t in T]; ch={m:2-q**m-q**(-m) for m in {abs(a-b) for a,b in combinations(T,2)}}
    if any(close(d,0*one) for d in dist): return False # base point
    eq=[[close(dist[i],dist[j]) for j in range(n)] for i in range(n)]; hc=[[close(dist[i],ch[abs(T[a]-T[b])]) for a,b in combinations(range(n),2)] for i in range(n)]
    idx={p:i for i,p in enumerate(combinations(range(n),2))}
    for t in tri:
        if any(eq[i][j] for i,j in combinations(t,2)): continue
        if any(hc[i][idx[p]] for i in t for p in combinations(t,2)): continue
        return False
    return True
def ev(p,q): return p(q)
def count(q,ks):
    pts=[]
    def add(z):
        if not ok(z,q): return
        if close(z[1],0*one) and close(z[2],0*one): return # centre
        for y in pts:
            if close(y[1],z[1]) and close(y[2],z[2]): return
        pts.append(z)
    for k in ks:
        x,y,z=[tuple(ev(c,q) for c in rows[i]) for i in k]
        D=det(x,y,z,(0,1,2))
        if D.contains(0): continue   # covered by pair pass below
        add((det(x,y,z,(3,1,2))/D,det(x,y,z,(0,3,2))/D,det(x,y,z,(0,1,3))/D))
    # pairs of atoms: both intersections, checked directly (covers generic 2-hit points and singular triples)
    for i,j in combinations(range(len(at)),2):
        a,b=at[i],at[j]
        if a[0]=='x' or (b[0]=='c' and a[1]==b[1]): continue
        r1=2-q**a[2]-q**(-a[2]); 
        if b[0]=='c':
            p,s=q**T[a[1]],q**T[b[1]]; r2=2-q**b[2]-q**(-b[2]); v=s-p; l2=(v*v.conjugate()).real; al=((r1-r2+l2)/(2*l2)); h2=r1.real/l2-(al*al).real
            h=(acb(h2) if not h2.contains(0) else acb(0)).sqrt(); J=acb(0,1)   # h2<0 kept as a complex point: only overcounts
            for sg in (1,-1): w=p+v*(al+J*h*sg); wb=p.conjugate()+v.conjugate()*(al-J*h*sg); add((1+w*wb,w,wb))
        else:
            e=(q**b[1]).sqrt(); p=q**T[a[1]]; u=(p/e); h2=r1.real-u.imag*u.imag
            h=(acb(h2) if not h2.contains(0) else acb(0)).sqrt()
            for sg in (1,-1): w=e*(u.real+h*sg); wb=e.conjugate()*(u.real+h*sg); add((1+w*wb,w,wb))
    return len(pts)
gen=[count(acb(0,arb(x)*pi/L).exp(),ident) for x in (0.123456789,0.5123456789,0.87654321)]
print("generic counts",gen,flush=True)
res=[]
for f,ks,rs in sp:
    for q in rs: res.append((count(q,list(ks)+ident),float((q.log().imag/pi).mid()),f.degree()))
res.sort(reverse=True); print("largest counts of z (count, t/pi, degree):",res[:12]); print("time %.0f"%(time.time()-t0))
