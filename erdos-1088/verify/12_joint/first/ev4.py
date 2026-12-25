# As ev2.py over Q(sqrt5)(T) and Q(sqrt2)(T): the mirror shapes (108,36), (135,45) with a point on a free circle. usage: ev4.py KIND -> KIND.in
import sys, itertools, random
from flint import fmpz_poly as ZP, fmpz, arb, acb, ctx, fmpq
ctx.prec=200
from mpmath import mp, mpf, nstr
mp.dps=50
one=ZP([1]); zero=ZP([0]); X=ZP([0,1])
class R:
    __slots__=('n','d')
    def __init__(s,n,d=one):
        if n==0: s.n,s.d=zero,one; return
        g=n.gcd(d)
        if g!=one: n=n//g; d=d//g
        if d[d.degree()]<0: n=-n; d=-d
        s.n,s.d=n,d
    def __add__(a,b): return R(a.n*b.d+b.n*a.d,a.d*b.d)
    def __sub__(a,b): return R(a.n*b.d-b.n*a.d,a.d*b.d)
    def __mul__(a,b): return R(a.n*b.n,a.d*b.d)
    def __truediv__(a,b): return R(a.n*b.d,a.d*b.n)
    def __neg__(a): return R(-a.n,a.d)
    def z(a): return a.n==0
    def __eq__(a,b): return a.n==b.n and a.d==b.d
    def __hash__(a): return hash((str(a.n),str(a.d)))
def I(k): return R(ZP([k]))
def qp(k): return R(X**k) if k>=0 else R(one,X**(-k))
KIND=sys.argv[1]
class R2:   # (a+b w)/d, w^2+w+1=0, canonical
    __slots__=('a','b','d')
    def __init__(s,a,d=one,b=zero):
        if a==0 and b==0: s.a=s.b=zero; s.d=one; return
        g=d.gcd(a).gcd(b)
        if g!=one: a=a//g;b=b//g;d=d//g
        if d[d.degree()]<0: a,b,d=-a,-b,-d
        s.a,s.b,s.d=a,b,d
    @property
    def n(s): return s.a*s.a-s.a*s.b+s.b*s.b
    def __add__(x,y): return R2(x.a*y.d+y.a*x.d,x.d*y.d,x.b*y.d+y.b*x.d)
    def __neg__(x): return R2(-x.a,x.d,-x.b)
    def __sub__(x,y): return x+(-y)
    def __mul__(x,y): return R2(x.a*y.a-x.b*y.b,x.d*y.d,x.a*y.b+x.b*y.a-x.b*y.b)
    def __truediv__(x,y): # conj(a+bw)=a-b-bw
        return x*R2((y.a-y.b)*y.d,y.n,-(y.b*y.d))
    def z(x): return x.a==0 and x.b==0
    def __eq__(x,y): return x.a==y.a and x.b==y.b and x.d==y.d
    def __hash__(x): return hash((str(x.a),str(x.b),str(x.d)))
if KIND=='TW': R=R2
W={'w':lambda:R2(zero,one,one),'W':lambda:R2(-one,one,-one)}
def PT(s,m): return (W[s]() if s in W else I(s))*qp(m)
def CJ(s,m): return (W['W' if s=='w' else 'w']() if s in W else I(s))*qp(-m)

import math
TH={'M':5,'N':2}[KIND[0]]   # M: (108,36), N: (135,45);  KIND = M:b or M:a
def FP(x): return x
from flint import fmpq_poly as QP
class R:   # (a+b*th)/d , a,b,d in Z[T]
    __slots__=('a','b','d')
    def __init__(s,a,d=one,b=zero):
        if a==0 and b==0: s.a=s.b=zero; s.d=one; return
        g=d.gcd(a).gcd(b)
        if g!=one: a=a//g;b=b//g;d=d//g
        if d[d.degree()]<0: a,b,d=-a,-b,-d
        s.a,s.b,s.d=a,b,d
    @property
    def n(s): return s.a*s.a-ZP([TH])*s.b*s.b if s.b!=0 else s.a
    def __add__(x,y): return R(x.a*y.d+y.a*x.d,x.d*y.d,x.b*y.d+y.b*x.d)
    def __neg__(x): return R(-x.a,x.d,-x.b)
    def __sub__(x,y): return x+(-y)
    def __mul__(x,y): return R(x.a*y.a+ZP([TH])*x.b*y.b,x.d*y.d,x.a*y.b+x.b*y.a)
    def __truediv__(x,y): return x*R(y.a*y.d,y.a*y.a-ZP([TH])*y.b*y.b,-(y.b*y.d))
    def z(x): return x.a==0 and x.b==0
    def __eq__(x,y): return x.a==y.a and x.b==y.b and x.d==y.d
    def __hash__(x): return hash((str(x.a),str(x.b),str(x.d)))
    def __str__(x): return str((x.a,x.b,x.d))
def I(k): return R(ZP([k]))
# polynomials over K as (a,b) numerators in Z[T]; gcd by Euclid, content removed
def deg(p): return max(p[0].degree(),p[1].degree())
def prim(p):
    c=fmpz(0)
    for x in p[0].coeffs()+p[1].coeffs(): c=c.gcd(x)
    return (p[0]//ZP([c]),p[1]//ZP([c])) if c!=0 else p
def monic(p): # multiply by conj of leading coeff => leading rational integer
    k=deg(p); a,b=p[0][k],p[1][k]; return prim((p[0]*a-p[1]*b*TH,p[1]*a-p[0]*b))
def rem(p,q): # q monic-ish (leading rational integer)
    q=monic(q); k=deg(q); l=q[0][k]
    while (p[0]!=0 or p[1]!=0) and deg(p)>=k:
        e=deg(p); a,b=p[0][e],p[1][e]; m=X**(e-k)
        p=(p[0]*l-m*(q[0]*a+q[1]*b*TH),p[1]*l-m*(q[1]*a+q[0]*b)); p=prim(p)
    return p
def kgcd(p,q):
    while q[0]!=0 or q[1]!=0: p,q=q,rem(p,q)
    return monic(p)
def Kel(p,d=one): return R(p[0],d,p[1])
def polyof(r): assert r.d.degree()==0,r.d; return r
def divx(p,g): r=Kel(p)/Kel(g); return r
def msqrt(x): # sqrt of element of K or None, x=fmpq pair
    a,b=x; N=a*a-TH*b*b
    def qs(v):
        if v<0: return None
        p,q=int(v.p),int(v.q); r,t=math.isqrt(p),math.isqrt(q); return fmpq(r,t) if r*r==p and t*t==q else None
    if b==0:
        r=qs(a)
        if r is not None: return (r,fmpq(0))
        r=qs(a/TH); return (fmpq(0),r) if r is not None else None
    m=qs(N)
    if m is None: return None
    for t in ((a+m)/2,(a-m)/2):
        r=qs(t)
        if r is not None and r!=0: return (r,b/(2*r))
    return None
def Kc(x): q=x[0].q*x[1].q; return R(ZP([int(x[0]*q)]),ZP([int(q)]),ZP([int(x[1]*q)]))
def sqfree(p): # Yun over K for p=(a,b): list of (monic factor, mult)
    out=[]; dp=(p[0].derivative(),p[1].derivative())
    if deg(p)<1: return out
    g=kgcd(p,dp); w=divx(p,g); w=(w.a,w.b); c=g; i=1
    w=monic(w)
    while deg(w)>0:
        y=kgcd(w,c) if deg(c)>0 else (one,zero)
        z=divx(w,y); z=monic((z.a,z.b))
        if deg(z)>0: out.append((z,i))
        w=y; 
        c=divx(c,y); c=monic((c.a,c.b)) if deg((c.a,c.b))>0 else (one,zero)
        i+=1
    return out
def lead(r): # leading coeff in K of polynomial element r/d (d const or poly leading)
    k=deg((r.a,r.b)); d=r.d[r.d.degree()]; return (fmpq(r.a[k],d),fmpq(r.b[k],d))
def squarepart(r): # r element with r.d=1 -> k,D  elements, r=k^2 D
    f=sqfree((r.a,r.b)); k=I(1); D=I(1)
    for g,e in f:
        for _ in range(e//2): k=k*Kel(g)
        if e%2: D=D*Kel(g)
    c=r/(k*k*D); assert c.a.degree()<1 and c.b.degree()<1 and c.d.degree()<1
    c=(fmpq(c.a[0],c.d[0]),fmpq(c.b[0],c.d[0])); m=msqrt(c)
    if m is not None: return k*Kc(m),D
    return k,D*Kc(c)
def sqrtel(r):
    k,D=squarepart(R(r.a*r.d,one,r.b*r.d)); return (k/R(r.d)) if D==I(1) else None
# element a+b*x over K, x^2=D
KIND=sys.argv[1]
PL=int(sys.argv[2]) if len(sys.argv)>2 else 0  # planted error
LINE=False
PL=int(sys.argv[2]) if len(sys.argv)>2 else 0
# KIND = F<base>:<c>:<r>  free circle centre c radius r ; or  X<base>:<ax>  axis point (ax,h)
TT=R(X)
q=lambda a,b,d:R(ZP([a]),ZP([d]),ZP([b]))
if KIND[0]=='M': WS=q(5,-1,8); cb,ca=q(1,1,4),q(1,-1,4); sb=I(1); sa=I(3)-I(4)*WS
else: WS=I(1); cb,ca=q(0,1,2),q(0,-1,2); sb=sa=q(0,1,2)
B=[(I(1),I(0)),(cb,sb),(cb,-sb),(ca,sa),(ca,-sa),(I(0),I(0))]
pb=(cb,sb) if KIND[2]=='b' else (ca,sa)
vx,vy=pb[0]-I(1),pb[1]
mu=I(-2)*(vx+WS*TT*vy)/(I(1)+WS*TT*TT)
if KIND=='M:x':
    WS=I(1); r5=q(-2,1,1); B=[(I(-1),I(0)),(I(1),I(0)),(r5,I(0)),(-r5,I(0)),(I(0),TT)]
if KIND[2] in 'ab': B.append((pb[0]+mu,pb[1]+mu*TT))
n=len(B)
def bd2(i,j):
    a,b=B[i],B[j]; return (a[0]-b[0])*(a[0]-b[0])+WS*(a[1]-b[1])*(a[1]-b[1])
NP=[p[0]*p[0]+WS*p[1]*p[1] for p in B]
S=set(); fcache={}
def facs(p):
    if p.degree()<1: return frozenset()
    k=str(p)
    if k not in fcache:
        fcache[k]=frozenset(str(f) for f,e in p.factor()[1])
        for f,e in p.factor()[1]: PO[str(f)]=f
    return fcache[k]
PO={}
def rec(p):
    if p!=0: S.update(facs(p))
D2={(i,j):bd2(i,j) for i in range(n) for j in range(n) if i!=j}
vals=list({v for v in D2.values()})
for a,b in itertools.combinations(vals,2): rec((a-b).n)
for a in vals: rec(a.n)
# rows
def bisrow(i,j):
    return (I(0),I(2)*(B[j][0]-B[i][0]),I(2)*WS*(B[j][1]-B[i][1]),NP[i]-NP[j])
def cirrow(i,r): return (I(1),I(-2)*B[i][0],I(-2)*WS*B[i][1],NP[i]-r)
T=[]
def nrm(r):
    p=next(x for x in r if not x.z()); return tuple(x/p for x in r)
for t in itertools.combinations(range(n),3):
    i,j,k=t; d=[D2[i,j],D2[j,k],D2[i,k]]
    if d[0]==d[1] or d[1]==d[2] or d[0]==d[2]: continue
    c=[bisrow(i,j),bisrow(j,k),bisrow(i,k)]
    if PL==1: c=c[:2]
    c+=[cirrow(x,r) for x in t for r in d]
    T.append([nrm(x) for x in c])
dim=2 if LINE else 3
def det(rows,cols):
    m=[[r[c] for c in cols] for r in rows]
    if len(m)==1: return m[0][0]
    if len(m)==2: return m[0][0]*m[1][1]-m[0][1]*m[1][0]
    return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
names={} # key-> element
def minors(rows):
    k=len(rows); return [det(rows,c) for c in itertools.combinations(range(dim+1),k)]
def recgcd(ms):
    g=zero
    for m in ms: g=g.gcd(m.n) if g!=0 else m.n
    rec(g)
done=set()
def solved(vec): # vec rational solution (dim comps +1). check the triples
    key=tuple(vec)
    if key in done: return
    done.add(key); ok=True; v=list(vec)+[I(1)]
    for t in T:
        res=[sum((r[i]*v[i] for i in range(dim+1)),I(0)) for r in t]
        if any(x.z() for x in res): continue
        ok=False
        for x in res: rec(x.n)
        break
    for x in vec: rec(x.d)
    if ok: names[('r',key)]=vec
seen=set()
def dfs(rows,Ti):
    # rows independent (generic); next triple not implied by rows
    k=len(rows)
    if k==dim:
        key=frozenset(rows)
        if key in seen: return
        seen.add(key)
        recgcd(minors(rows))
        cols=list(range(dim)); D=det(rows,cols)
        if D.z(): rec_all=[rec(m.n) for m in minors(rows)]; return   # inconsistent generically
        rec(D.n)
        vec=[]
        for i in range(dim):
            m=[[(-r[dim] if c==i else r[c]) for c in cols] for r in rows]; vec.append(det(m,cols)/D)
        if not LINE:
            Q=vec[1]*vec[1]+WS*vec[2]*vec[2]-vec[0]
            if not Q.z(): rec(Q.n); return
        solved(vec); return
    while Ti<len(T):
        dep=False
        for c in T[Ti]:
            if all(m.z() for m in minors(rows+[c])): dep=True;break
        if not dep: break
        Ti+=1
    if Ti==len(T):
        names[('two' if k==2 else 'FREE',frozenset(rows))]=rows; return
    for c in T[Ti]: 
        if k>=1: recgcd(minors(rows+[c]))
        dfs(rows+[c],Ti+1)
for c in T[0]: dfs([c],1)
free=[k for k in names if k[0]=='FREE']
# build names as elements (coords a+b x)
class N: pass
NM={}
def E(a,b=None): return (a,b if b is not None else I(0))
for k,v in names.items():
    if k[0]=='FREE': continue
    o=N()
    def base(U,w,wp): return any((U-I(2)*p[0]*w-I(2)*WS*p[1]*wp+NP[i]).z() for i,p in enumerate(B))
    if k[0]=='r':
        U,w,wp=v; o.D=I(1); o.U,o.w,o.wp=E(U),E(w),E(wp)
        if base(U,w,wp): continue
        NM[('r',tuple(v))]=o; continue
    a,b=v
    for e in (1,2,0):
        cols=[c for c in range(3) if c!=e]; D=det([a,b],cols)
        if not D.z(): break
    rec(D.n)
    def sol(r1,r2): return ((r1*b[cols[1]]-a[cols[1]]*r2)/D,(a[cols[0]]*r2-r1*b[cols[0]])/D)
    P0=sol(-a[3],-b[3]); P1=sol(-a[e],-b[e])
    if e==0:
        w,wp=P0; vs=[(E(w*w+WS*wp*wp),E(w),E(wp),one)]
    else:
        U0,W0=P0;U1,W1=P1
        A,Bq,Cq=(I(1)+WS*W1*W1,I(2)*WS*W0*W1-U1,WS*W0*W0-U0) if e==1 else (WS+W1*W1,I(2)*W0*W1-U1,W0*W0-U0)
        disc=Bq*Bq-I(4)*A*Cq; rec(disc.n); rec(disc.d); rec(A.n)
        if disc.z(): roots=[(-(Bq)/(I(2)*A),I(0))]; Dp=I(1)
        else:
            k2,Dp=squarepart(R(disc.a*disc.d,one,disc.b*disc.d))
            f=k2/R(disc.d)/(I(2)*A); roots=[(-Bq/(I(2)*A),f)]
            if Dp==I(1): roots=[(roots[0][0]+f,I(0)),(roots[0][0]-f,I(0))]
        vs=[]
        for al,be in roots:
            v0=(al,be); v1=(W0+W1*al,W1*be); u=(U0+U1*al,U1*be)
            vs.append((u,v0,v1,Dp) if e==1 else (u,v1,v0,Dp))
    for u,w,wp,Dp in vs:
        be=[u[1],w[1],wp[1]]; o=N()
        if all(x.z() for x in be):
            if base(u[0],w[0],wp[0]): continue
            o.D=I(1);o.U,o.w,o.wp=u,w,wp; NM[('r',(u[0],w[0],wp[0]))]=o; continue
        f=next(x for x in be if not x.z())
        if (f.a[f.a.degree()] if f.a!=0 else f.b[f.b.degree()])<0: u,w,wp=[(p[0],-p[1]) for p in (u,w,wp)]
        o.D=Dp;o.U,o.w,o.wp=u,w,wp; NM[('q',u,w,wp,str(Dp))]=o
print(KIND,'generic names',len(NM),'(quadratic',sum(k[0]=='q' for k in NM),') free',len(free),'factors',len(S),flush=True)
# pair events
def pairtypes(a,b):
    # yields function giving list of distance dict & norm
    if LINE:
        HH=(a.H*b.H); r=sqrtpoly(HH.n*HH.d)
        base=a.s+b.s-I(2)*a.u*b.u
        if a is b: yield 'mir',lambda R_:(I(4)*a.H-R_).n ; return
        if r is not None:
            rr=R(r,HH.d)
            for s in(2,-2): yield s,(lambda R_,s=s:(base+I(s)*rr-R_).n)
        else: yield 0,lambda R_:((base-R_)*(base-R_)-I(4)*HH).n
def quadnorm(A,D1,D2):
    a,b,c,d=A # a+bx+cy+dxy
    pass
    e=a*a+D1*b*b-D2*(c*c+D1*d*d); f=I(2)*(a*b-D2*c*d); return (e*e-D1*f*f).n
npe=0; always=0; SP=set()
L=list(NM.values())
def bases(): 
    r=list(range(n)); 
    return r
def dist_circ(o,i):
    p=B[i]; return tuple(o.U[t]-I(2)*p[0]*o.w[t]-I(2)*WS*p[1]*o.wp[t]+(NP[i] if t==0 else I(0)) for t in (0,1))
def bdist(i,j):
    if 'O' in(i,j): return I(1)
    return D2[i,j]
def handle(diffs):
    global always
    G=None
    for S1 in diffs:
        if S1 is None: continue
        G=S1 if G is None else G&S1
        if not G: return
    if G is None: always+=1
    else: SP.update(G)
def process(dz,dzp,normfun,zzn):
    # dz[i]: element of z dist, etc; normfun(kind,i,kind2,j)
    c={}
    def nf(*k):
        if k not in c:
            v=normfun(*k); c[k]=None if v==0 else facs(v)
        return c[k]
    global always
    G=None
    for i,j in itertools.combinations(bases(),2):
        ks=[('z',i,'z',j),('w',i,'w',j)]+[('z',p,'w',r) for p in(i,j) for r in(i,j)]+[(k,p,'b',(i,j)) for k in 'zw' for p in(i,j)]+[('zz',0,k,p) for k in 'zw' for p in(i,j)]+[('zz',0,'b',(i,j))]
        u=set(); ok=False
        for k in ks:
            kk=(k[0],k[1],'b',D2[k[3]]) if k[2]=='b' else k
            f=nf(*kk)
            if f is None: ok=True;break
            u|=f
        if ok: continue
        G=u if G is None else G&u
        if not G: return
    if G is None: always+=1
    else: SP.update(G)
for ia,a in enumerate(L):
    for b in L[ia:]:
        if LINE:
            dl={'z':[a.s-I(2)*B[i]*a.u+B[i]*B[i] for i in range(n)],'w':[b.s-I(2)*B[i]*b.u+B[i]*B[i] for i in range(n)]}
            for _,zz in pairtypes(a,b):
                def nf(k,i,k2,j):
                    r=j if k2=='b' else dl[k2][j]
                    if k=='zz': return zz(r)
                    return (dl[k][i]-r).n
                process(None,None,nf,None)
        else:
            da={i:dist_circ(a,i) for i in bases()}; db={i:dist_circ(b,i) for i in bases()}
            if a is b:
                if a.D==I(1): continue
                cases=[(-1,)]
            else:
                pr=sqrtel(a.D*b.D) if not a.D==I(1) and not b.D==I(1) else None
                cases=[(1,),(-1,)] if pr is not None else [None]
            for cs in cases:
                if cs is not None:  # y = cs* pr/D1 * x  (y^2=D2)
                    e=I(cs[0]) if a is b else I(cs[0])*pr/a.D
                    conv=lambda p:(p[0],p[1]*e)
                    Dx=a.D
                    el={'z':da,'w':{i:conv(p) for i,p in db.items()}}
                    mul=lambda p,q:(p[0]*q[0]+Dx*p[1]*q[1],p[0]*q[1]+p[1]*q[0])
                    bw,bwp,bU=conv(b.w),conv(b.wp),conv(b.U)
                    m1=mul(a.w,bw);m2=mul(a.wp,bwp)
                    ZZ=tuple(a.U[t]+bU[t]-I(2)*(m1[t]+WS*m2[t]) for t in(0,1))
                    def nf(k,i,k2,j):
                        p=ZZ if k=='zz' else el[k][i]; r=(j,I(0)) if k2=='b' else el[k2][j]
                        A,Bb=p[0]-r[0],p[1]-r[1]; return (A*A-Dx*Bb*Bb).n if not Bb.z() else A.n
                else:
                    z4=I(0)
                    m=lambda p,q:(p[0]*q[0],p[1]*q[0],p[0]*q[1],p[1]*q[1])
                    el={'z':{i:(p[0],p[1],z4,z4) for i,p in da.items()},'w':{i:(p[0],z4,p[1],z4) for i,p in db.items()}}
                    m1=m(a.w,b.w);m2=m(a.wp,b.wp)
                    ZZ=[-(I(2)*(m1[t]+WS*m2[t])) for t in range(4)]; ZZ[0]=ZZ[0]+a.U[0]+b.U[0]; ZZ[1]=ZZ[1]+a.U[1]; ZZ[2]=ZZ[2]+b.U[1]
                    def nf(k,i,k2,j):
                        p=ZZ if k=='zz' else el[k][i]; r=(j,z4,z4,z4) if k2=='b' else el[k2][j]
                        return quadnorm([p[t]-r[t] for t in range(4)],a.D,b.D)
                process(None,None,nf,None)
print('pair events factors',len(SP),'always compat types',always,flush=True)
pts=[]
def m(x): return mpf(x.mid().str(60,radius=False).strip('[]'))
for f in S|SP:
    for z,_ in PO[f].complex_roots():
        if z.imag.contains(0):
            x=m(z.real)
            pts.append((x,f))
pts.sort()
def emit(fh,l,x):
    from mpmath import sqrt
    h=lambda p:sum(mpf(int(p[i]))*x**i for i in range(p.degree()+1))
    ev=lambda r:(h(r.a)+h(r.b)*sqrt(mpf(TH)))/h(r.d)
    P=[(ev(p[0]),ev(p[1])*sqrt(ev(WS))) for p in B]
    mn=min((a[0]-b[0])**2+(a[1]-b[1])**2 for a,b in itertools.combinations(P,2))
    if mn<1e-20: print('base merge at',nstr(x,8)); return
    fh.write(f'{l} {len(P)} '+' '.join(nstr(c,36) for p in P for c in p)+'\n')
xs=[]
for x,f in pts:
    if not xs or x-xs[-1]>mpf(10)**-40: xs.append(x)
gaps=[b-a for a,b in zip(xs,xs[1:])]
print('special t',len(xs),'min gap',nstr(min(gaps),3),'smallest',nstr(xs[0],5),'largest',nstr(xs[-1],12))
with open(KIND+('' if not PL else f'.p{PL}')+'.in','w') as fh:
    for x in xs: emit(fh,'S:'+nstr(x,20),x)
    e=[xs[0]*3-1]+xs+[xs[-1]*3+1]
    for a,b in zip(e,e[1:]):
        if b-a>1e-30: emit(fh,'G:'+nstr((a+b)/2,20),(a+b)/2)
