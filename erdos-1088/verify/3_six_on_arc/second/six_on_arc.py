# 6 equally spaced points q^0..q^5, q=e^{it}, 0<5t<pi. Unknown (U,w,v), U=|w|^2+1, v=conj w. EVERY t, exact.
import itertools as I, sys, time
from flint import fmpz_poly as Z, arb, acb, ctx
ctx.prec=200
def X(k): return Z([0]*k+[1])
def axis(m): return (Z(0),Z([1]),-X(m),Z(0))                 # w = q^m v, m=j+k
def circ(i,d):                                               # U-w q^-i - v q^i = 2-q^d-q^-d ; times q^(i+5)
    return (X(i+5),-X(5),-X(2*i+5),2*X(i+5)-X(i+5+d)-X(i+5-d))
C=[('A',m) for m in range(1,10)]+[('C',i,d) for i in range(6) for d in range(1,6)]
R={c:(axis(c[1]) if c[0]=='A' else circ(c[1],c[2])) for c in C}
TR=[]
for i,j,k in I.combinations(range(6),3):
    if j-i==k-j: continue
    ds=(j-i,k-j,k-i)
    TR.append(frozenset([('A',i+j),('A',j+k),('A',i+k)]+[('C',p,d) for p in (i,j,k) for d in ds]))
assert len(TR)==14
AX=[('A',m) for m in range(1,10)]
cov=lambda S:all(S&t for t in TR)
assert not any(cov({c}) for c in C)
def clos(a,b):
    s={a,b}
    if a[0]=='C'==b[0] and a[2]==b[2]: s.add(('A',a[1]+b[1]))
    if a[0]=='A'!=b[0]:
        j=a[1]-b[1]
        if 0<=j<=5 and j!=b[1]: s.add(('C',j,b[2]))
        # C(i,d) and axis m imply the mirror circle
    if b[0]=='A'!=a[0]: return clos(b,a)
    return frozenset(s)
def det3(a,b,c,cols):
    i,j,k=cols
    return a[i]*(b[j]*c[k]-b[k]*c[j])-a[j]*(b[i]*c[k]-b[k]*c[i])+a[k]*(b[i]*c[j]-b[j]*c[i])
def sol(t):
    a,b,c=[R[x] for x in t]
    return det3(a,b,c,(0,1,2)),det3(a,b,c,(3,1,2)),det3(a,b,c,(0,3,2)),det3(a,b,c,(0,1,3))  # D,DU,Dw,Dv
def quad(s): D,U,w,v=s; return U*D-w*v-D*D
if __name__=="__main__":
    t0=time.time()
    pairs=set()
    for a,b in I.combinations(C,2):
        if a[0]=='A'==b[0]: continue
        if a[0]=='C'==b[0] and a[1]==b[1]: continue
        pairs.add(clos(a,b))
    two=[p for p in pairs if cov(p)]
    print("curve pairs whose closure covers all triples for every t:",len(two),[sorted(p) for p in two])
    # branching: every other non-centre z lies on a rank-3 triple built by successive uncovered scalene triples
    trip=set()
    for a in TR[0]:
        for t1 in [t for t in TR if a not in t][:1]:
            for b in t1:
                if a[0]=='A'==b[0] or (a[0]=='C'==b[0] and a[1]==b[1]): continue
                cl=clos(a,b); un=[t for t in TR if not cl&t]
                if not un: continue
                for c in un[0]:
                    if any((c[0]=='A'==x[0]) or (c[0]=='C'==x[0] and c[1]==x[1]) for x in cl): continue
                    trip.add(tuple(sorted((a,b,c))))
    print("rank-3 triples to test:",len(trip))
    S={};ident=[];fs={}
    for t in trip:
        s=sol(t)
        if s[0]==0:      # axis a+b with C(a,d),C(b,d'), d!=d': axis forces |z-a|=|z-b|, so empty for every t
            ax=[c for c in t if c[0]=='A']; ci=[c for c in t if c[0]=='C']
            assert len(ax)==1 and ax[0][1]==ci[0][1]+ci[1][1] and ci[0][2]!=ci[1][2]; continue
        S[t]=s
        p=quad(s)
        if p==0: ident.append(t); continue
        for g,_ in p.factor()[1]:
            if g.degree()>=1: fs.setdefault(tuple(int(c) for c in g.coeffs()),[]).append(t)
    print("identically consistent:",len(ident),"factors:",len(fs))
    def angles(g):
        out=[]
        for z,_ in Z(list(g)).complex_roots():
            if abs(z).contains(1):
                th=z.arg()
                if not(th<=0) and not(5*th>=arb.pi()): out.append(float(th)*180/3.141592653589793)
        return out
    def rowsrc(c): return R[c]
    def pts(ts,g):
        return ptsmd(ts,(lambda p:p) if g is None else (lambda p:divmod(p,g)[1]))
    def ptsmd(ts,md):
        G=[]
        for t in ts:
            D,U,w,v=S[t]
            assert md(D)!=0,("det vanishes",t)
            if any(md(w*G2[0]-G2[2]*D)==0 and md(U*G2[0]-G2[1]*D)==0 for G2 in G): continue
            G.append((D,U,w,v))
        res=[]
        for D,U,w,v in G:
            inc=frozenset(c for c in C if md(R[c][0]*U+R[c][1]*w+R[c][2]*v-R[c][3]*D)==0)
            if cov(inc):
                kind='centre' if md(w)==0 else ('base' if any(md(w-X(k)*D)==0 for k in range(6)) else ('oncircle' if md(U-2*D)==0 else 'z'))
                res.append((kind,inc))
        return res
    from collections import Counter
    gen=pts(ident,None); print("generic t rank-3 points:",Counter(k for k,_ in gen)); 
    for k,i in gen: 
        if k!='centre' : print("  ",k,sorted(i))
    from flint import fmpq_poly as Qp
    def pts2(ts,g):
        G0=Qp(list(g))
        md=lambda p:Qp([int(x) for x in p.coeffs()])%G0
        return ptsmd(ts,md)
    out=[];nr=0
    monic=0
    for g,ts in fs.items():
        an=angles(g)
        if not an: continue
        nr+=1
        gg=Z(list(g))
        # pseudo-reduction for non-monic g: use fmpq_poly
        if abs(g[-1])!=1:
            monic+=1
        P=pts2(ts+ident,g) if abs(g[-1])!=1 else pts(ts+ident,gg)
        k=Counter(k for k,_ in P)
        new=sum(1 for kk,inc in P if kk in('z','oncircle') and not any(p<=inc for p in two))
        out.append((new+2*len(two),dict(k),g if len(g)<12 else len(g)-1,[round(a,4) for a in an]))
    out.sort(key=lambda x:-x[0])
    print("factors with root in range:",nr,"nonmonic",monic,"; largest DISTINCT non-centre, non-base counts (12 generic + rank-3 points not on a generic pair):")
    for o in out[:12]: print(o)
    print(Counter(o[0] for o in out),"time",round(time.time()-t0,1))
