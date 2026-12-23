# Claim C7 with certified ball arithmetic (Arb).  usage: ap_balls.py n M    (a = M b, n intervals of b)
# Upper bound, for every b with 0 <= Mb <= 90 degrees, for the number of pairwise compatible points z given by two-condition systems,
# plus the number of points given by the other systems at the special b.  Coordinates are divided by b, so b = 0 is no exception.
# All real numbers are balls. Only at the end are balls replaced by intervals with double endpoints; each endpoint is checked to be
# on the outer side of the ball, and after that doubles are only compared, never computed with.
import sys, math, itertools, collections, numpy as np, networkx as nx
from flint import arb, fmpq, fmpz_poly, ctx
from ap import names, XS, M      # exact list of names (integers); no floating point enters
import extras
n=int(sys.argv[1]); ctx.prec=80
hull=lambda x,y:x.union(y)
sq=lambda x:x*x                  # x**2 can return nan in python-flint for some balls around 0
def sinc(x): return arb(1) if x==0 else x.sin()/x
def outer(x):                    # doubles l <= x <= h, certified
    assert x.is_finite()
    l,h=float(x.lower()),float(x.upper())
    while not arb(l)<=x.lower(): l=math.nextafter(l,-math.inf)
    while not arb(h)>=x.upper(): h=math.nextafter(h,math.inf)
    return l,h
def bound(k):
    lo,hi=(arb.pi()*arb(fmpq(j,2*M*n)) for j in (k,k+1)); b=hull(lo,hi)
    S=lambda k:arb(0) if k==0 else half(abs(k))                             # sin(|k|b/2)/b
    sc={}
    def half(k):                 # (k/2) sinc(kb/2), decreasing in b while kb/2 < 4.49
        if k not in sc: t=arb(k)/2; assert t*hi<4.49; sc[k]=hull(t*sinc(t*lo),t*sinc(t*hi))
        return sc[k]
    X=lambda k:arb(0) if k==0 else (half(2*k) if k>0 else -half(-2*k))     # sin(kb)/b
    Y=lambda k:2*b*sq(S(k))                                                 # (1-cos kb)/b
    c=lambda g:2*S(g)                                                      # chord/b
    def cs(t):                   # cos, sin of t b/2
        l,h=abs(t)*lo/2,abs(t)*hi/2; assert h<1.57
        s=hull(l.sin(),h.sin()); return hull(l.cos(),h.cos()),(s if t>=0 else -s)
    P={k:(X(k),Y(k)) for k in XS}; pts=[]
    for nm in names:
        if nm[0]=='R':
            _,i,j,k_=nm; e=i+j-k_; z=(X(i)+X(j)-X(e),Y(i)+Y(j)-Y(e))
        else:
            i,g,j,h,s=nm; L=c(j-i); r2=sq(c(g))
            x=L/2 if g==h else (sq(L)+r2-sq(c(h)))/(2*L)
            h2=r2-sq(x)
            if h2<0: continue
            H=hull(arb(h2.lower()).max(arb(0)).sqrt(),h2.upper().sqrt())*s
            C,Sn=cs(i+j); z=(X(i)+x*C-H*Sn,Y(i)+x*Sn+H*C)
        pts.append(z)
    N=len(pts); d2=lambda p,q:sq(p[0]-q[0])+sq(p[1]-q[1])
    dz={p:np.array([outer(d2(z,P[p])) for z in pts]) for p in XS}
    I,J=np.triu_indices(N,1); zz=np.array([outer(d2(pts[u],pts[v])) for u,v in zip(I,J)]).reshape(-1,2)
    ov=lambda p,q:(p[...,0]<=q[...,1])&(q[...,0]<=p[...,1]); ok=np.ones(len(I),bool)
    for i,j in itertools.combinations(XS,2):
        d=[zz,dz[i][I],dz[j][I],dz[i][J],dz[j][J],np.array(outer(sq(c(j-i))))]; o=np.zeros(len(I),bool)
        for u,v in itertools.combinations(d,2): o|=ov(u,v)
        ok&=o
    G=nx.Graph(); G.add_nodes_from(range(N)); G.add_edges_from((int(I[t]),int(J[t])) for t in np.nonzero(ok)[0])
    return max(len(q) for q in nx.find_cliques(G))
ctx.prec=400; E=extras.extra(M)
x=fmpz_poly([0,1])               # roots cut off near the end b = 90/M degrees: must be the end itself, i.e. a root of unity
top=arb.pi()/(2*M); cut=0
for key,p in extras.PO.items():
    for r,_ in p.complex_roots():
        if (abs(r)-1).contains(0) and r.real>0 and r.imag>0 and not r.arg()>top and not any(r.overlaps(q) for q in extras.RC[key]):
            assert r.arg().contains(top) and (x**360-1)%p==0; cut+=1
print('special b:',len(E),'; roots at the end of the range, left out:',cut)
extra=collections.Counter()      # interval -> largest number of further points at a special b in it
for cnt,q in extras.BALLS:
    t=q.arg()/top*n; k0=int(float(t.mid())); hit=0
    for k in (k0-1,k0,k0+1):
        if 0<=k<n and not (t<k or t>k+1): extra[k]=max(extra[k],cnt); hit+=1
    assert hit
ctx.prec=80; H=collections.Counter(); tot=[]
for k in range(n):
    q=bound(k); H[q]+=1; tot.append((q+extra[k],q,extra[k],round(90/M*k/n,4)))
print('a =',M,'b; names',len(names),'intervals',n,'clique bounds',sorted(H.items()))
print('MAX of clique + further points:',max(tot)[0],'  largest (sum, clique, further, b in degrees):',sorted(tot,reverse=True)[:6])
