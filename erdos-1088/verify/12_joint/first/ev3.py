# As ev.py for family A, with the conditions of three new points (exact generic clique off the axis). usage: ev3.py A -> A.in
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
def sqrtpoly(n):  # exact sqrt of poly or None
    if n==0: return zero
    c,f=n.factor(); c=int(c)
    if c<0: return None
    import math
    r=math.isqrt(c)
    if r*r!=c: return None
    o=ZP([r])
    for g,e in f:
        if e%2: return None
        o*=g**(e//2)
    return o
def squarepart(n): # n = k^2*D
    c,f=n.factor(); k=one; D=ZP([int(c)])
    for g,e in f:
        k*=g**(e//2)
        if e%2: D*=g
    return k,D
# element a+b*x over K, x^2=D
KIND=sys.argv[1]
PL=int(sys.argv[2]) if len(sys.argv)>2 else 0  # planted error
LINE=KIND in ('S','A','B')
if LINE:
    B={'S':[I(-1),-R(X),I(0),R(X),I(1)],'A':[I(-1),-R(X),R(X),I(1)],'B':[I(0),R(X),R(2*X),I(1)]}[KIND]
    lo,hi=0.0,1.0
else:
    # angle multiples (sign, m): point sign*q^m
    fam={'Q1':[0,1,2,3,5],'Q2':[0,1,2,3,6],'Q3':[0,1,2,4,5],'Q4':[0,1,2,4,7],'Q5':[0,2,4,5,8]}
    if KIND in fam: B=[(1,m) for m in fam[KIND]]; hi=1/(2*max(fam[KIND]))
    elif KIND=='AP': B=[(1,m) for m in(0,1,-1,2,-2)]; hi=.5
    elif KIND=='T3': B=[(1,m) for m in(0,1,-1,3,-3)]; hi=.5
    elif KIND=='PI': B=[(1,0),(1,1),(1,-1),(-1,1),(-1,-1)]; hi=.5
    elif KIND=='TW': B=[(1,0),('w',0),('W',0),(1,1),(1,-1)]; hi=.5
    lo=0.0
n=len(B)
def bd2(i,j):
    if LINE: d=B[i]-B[j]; return d*d
    return I(2)-PT(*B[i])*CJ(*B[j])-PT(*B[j])*CJ(*B[i])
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
    if LINE: return (I(2),I(0),-(B[i]+B[j]))
    return (I(0),I(1),-(PT(*B[i])*PT(*B[j])),I(0))
def cirrow(i,r):
    if LINE: return (I(-2)*B[i],I(1),B[i]*B[i]-r)
    s,m=B[i]; return (I(1),-(CJ(s,m)),-(PT(s,m)),-r)
T=[]
for t in itertools.combinations(range(n),3):
    i,j,k=t; d=[D2[i,j],D2[j,k],D2[i,k]]
    if d[0]==d[1] or d[1]==d[2] or d[0]==d[2]: continue
    c=[bisrow(i,j),bisrow(j,k),bisrow(i,k)]
    if PL==1: c=c[:2]
    c+=[cirrow(x,r) for x in t for r in d]
    T.append(c)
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
            Q=vec[1]*vec[2]+I(1)-vec[0]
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
    if k[0]=='r':
        if LINE:
            o.u,o.s=v; H=o.s-o.u*o.u; o.H=H
            if H.z() : continue
            rec(H.n); NM[('r',tuple(v))]=o
        else:
            U,w,wp=v; o.D=one; o.U,o.w,o.wp=E(U),E(w),E(wp)
            z0=U-I(1); rec(z0.n)
            if z0.z(): continue
            if any((U-w*(CJ(s,m))-wp*(PT(s,m))).z() for s,m in B): continue
            NM[('r',tuple(v))]=o
    else:
        # rows r1,r2 over (U,w,w',1): param U,w' in terms of w
        a,b=v; cols=(0,2); D=det([a,b],cols)
        if D.z():
            assert a[0].z() and b[0].z(); continue  # two bisectors: only O
        rec(D.n)
        def sol(rhs1,rhs2): return ((rhs1*b[2]-a[2]*rhs2)/D,(a[0]*rhs2-rhs1*b[0])/D)
        U0,W0=sol(-a[3],-b[3]); U1,W1=sol(-a[1],-b[1])   # U=U0+U1 w, w'=W0+W1 w
        # U = w w' +1 : W1 w^2 + (W0-U1) w + 1-U0 =0
        A=W1; Bq=W0-U1; Cq=I(1)-U0
        if A.z(): print('A=0 case'); continue
        disc=Bq*Bq-I(4)*A*Cq; rec(disc.n); rec(disc.d); rec(A.n)
        k2,Dp=squarepart(disc.n*disc.d); 
        if disc.z(): roots=[(-(Bq)/(I(2)*A),I(0))]; Dp=one
        else:
            f=R(k2,disc.d)/(I(2)*A); roots=[(-Bq/(I(2)*A),f)]
            if Dp==one: roots=[(roots[0][0]+f,I(0)),(roots[0][0]-f,I(0))]
        for al,be in roots:
            o=N(); o.D=Dp if not be.z() else one; o.w=(al,be); o.U=(U0+U1*al,U1*be); o.wp=(W0+W1*al,W1*be)
            if be.z():
                U,w,wp=o.U[0],o.w[0],o.wp[0]
                if (U-I(1)).z() or any((U-w*(CJ(s,m))-wp*(PT(s,m))).z() for s,m in B): continue
                key=('r',(U,w,wp))
            else: key=('q',o.w,str(o.D))
            if key[0]=='q' and be.n[be.n.degree()]<0: o.w,o.U,o.wp=[(p[0],-p[1]) for p in(o.w,o.U,o.wp)]; key=('q',o.w,str(o.D))
            NM[key]=o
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
    D1=R(D1);D2=R(D2)
    e=a*a+D1*b*b-D2*(c*c+D1*d*d); f=I(2)*(a*b-D2*c*d); return (e*e-D1*f*f).n
npe=0; always=0; SP=set()
L=list(NM.values())
def bases(): 
    r=list(range(n)); 
    return r if LINE else r+['O']
def dist_circ(o,i):
    if i=='O': return (o.U[0]-I(1),o.U[1])
    s,m=B[i]; f=CJ(s,m); g=PT(s,m); return tuple(o.U[t]-o.w[t]*f-o.wp[t]*g for t in(0,1))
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
    res=[]
    for i,j in itertools.combinations(bases(),2):
        ks=[('z',i,'z',j),('w',i,'w',j)]+[('z',p,'w',r) for p in(i,j) for r in(i,j)]+[(k,p,'b',(i,j)) for k in 'zw' for p in(i,j)]+[('zz',0,k,p) for k in 'zw' for p in(i,j)]+[('zz',0,'b',(i,j))]
        u=set(); ok=False
        for k in ks[:(15 if PL!=2 else 14)]:
            if k[2]=='b': kk=(k[0],k[1],'b',D2[k[3]] if 'O' not in k[3] else I(1))
            else: kk=k
            f=nf(*kk)
            if f is None: ok=True;break
            u|=f
        res.append(None if ok else frozenset(u))
        if not ok and not u: return
    # include the 15th: zz vs bb counted
    handle(res)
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
                if a.D==one: continue
                cases=[(-1,)]
            else:
                pr=sqrtpoly(a.D*b.D) if a.D!=one and b.D!=one else None
                cases=[(1,),(-1,)] if pr is not None else [None]
            for cs in cases:
                if cs is not None:  # y = cs* pr/D1 * x  (y^2=D2)
                    e=I(cs[0]) if a is b else R(ZP([cs[0]])*pr,a.D)
                    conv=lambda p:(p[0],p[1]*e)
                    Dx=R(a.D)
                    el={'z':da,'w':{i:conv(p) for i,p in db.items()}}
                    mul=lambda p,q:(p[0]*q[0]+Dx*p[1]*q[1],p[0]*q[1]+p[1]*q[0])
                    bw,bwp,bU=conv(b.w),conv(b.wp),conv(b.U)
                    m1=mul(a.w,bwp);m2=mul(a.wp,bw)
                    ZZ=tuple(a.U[t]+bU[t]-m1[t]-m2[t]-(I(2) if t==0 else I(0)) for t in(0,1))
                    def nf(k,i,k2,j):
                        p=ZZ if k=='zz' else el[k][i]; r=(j,I(0)) if k2=='b' else el[k2][j]
                        A,Bb=p[0]-r[0],p[1]-r[1]; return (A*A-Dx*Bb*Bb).n if not Bb.z() else A.n
                else:
                    z4=I(0)
                    m=lambda p,q:(p[0]*q[0],p[1]*q[0],p[0]*q[1],p[1]*q[1])
                    el={'z':{i:(p[0],p[1],z4,z4) for i,p in da.items()},'w':{i:(p[0],z4,p[1],z4) for i,p in db.items()}}
                    m1=m(a.w,b.wp);m2=m(a.wp,b.w)
                    ZZ=[-m1[t]-m2[t] for t in range(4)]; ZZ[0]=ZZ[0]+a.U[0]+b.U[0]-I(2); ZZ[1]=ZZ[1]+a.U[1]; ZZ[2]=ZZ[2]+b.U[1]
                    def nf(k,i,k2,j):
                        p=ZZ if k=='zz' else el[k][i]; r=(j,z4,z4,z4) if k2=='b' else el[k2][j]
                        return quadnorm([p[t]-r[t] for t in range(4)],a.D,b.D)
                process(None,None,nf,None)
print('pair events factors',len(SP),'always compat types',always,flush=True)

if LINE and KIND=='A':
    # triple level events: {z1,z2,z3,p}. names off axis, classes of H
    from flint import fmpz_mod_poly_ctx
    LL=[o for o in L if not o.u.z()]
    cls=[]
    for o in LL:
        k2,D=squarepart(o.H.n*o.H.d)
        o.e=R(k2,o.H.d); o.D=D
    print('off-axis names',len(LL),'classes',len({str(o.D) for o in LL}),flush=True)
    # signed points (i,sg); numeric generic pair compat at a random rational via exact fmpq
    x0=fmpq(4312311,10000019)
    def ev(r): return r.n(x0)/r.d(x0)
    import math
    sg=[(o,s) for o in LL for s in (1,-1)]
    def dzz(a,b): # (rational, coefficient, radical poly) of |zz'|^2 ; None radical if rational
        o,s=a;q,t=b; base=o.s+q.s-I(2)*o.u*q.u; c=I(-2*s*t)*o.e*q.e
        if o.D==q.D: return (base+c*R(o.D),None,None)
        return (base,c,(str(o.D),str(q.D)))
    PD={str(o.D):o.D for o in LL}
    dp=lambda a,i:a[0].s-I(2)*B[i]*a[0].u+B[i]*B[i]
    DP={(k,i):dp((o,1),i) for k,o in enumerate(LL) for i in range(n)}   # sg[t][0] is LL[t//2]
    def eqgen(p,q): # generic equality of two distances (rat,c,rad)
        if p[2]!=q[2] and not (p[2] and q[2] and set(p[2])==set(q[2])): return False
        return p[0]==q[0] and (p[1] is None or p[1]==q[1])
    def comp(sets): # any two generically equal
        return any(eqgen(x,y) for x,y in itertools.combinations(sets,2))
    rat=lambda r:(r,None,None)
    ZZc={}
    def zz(i,j):
        if (i,j) not in ZZc: ZZc[i,j]=dzz(sg[i],sg[j])
        return ZZc[i,j]
    m_=len(sg); G=[[False]*m_ for _ in sg]
    for i in range(m_):
        for j in range(i+1,m_):
            G[i][j]=G[j][i]=all(comp([zz(i,j),rat(D2[p,q])]+[rat(DP[t//2,r]) for t in(i,j) for r in(p,q)]) for p,q in itertools.combinations(range(n),2))
    ntr=0;gt=0;TR={}
    def normdiff(x,y):
        a=x[0]-y[0]
        if x[1] is None and y[1] is None: return a.n
        if x[1] is None or y[1] is None or set(x[2])==set(y[2]):
            r=x[2] or y[2]; c=(x[1] or I(0))-(y[1] or I(0)); return (a*a-c*c*R(PD[r[0]]*PD[r[1]])).n
        return quadnorm([a,x[1],-y[1],I(0)],PD[x[2][0]]*PD[x[2][1]],PD[y[2][0]]*PD[y[2][1]])
    R.__bool__=lambda s:True
    SP3=set()
    gen3=set()
    for i,j,k in itertools.combinations(range(m_),3):
        if not(G[i][j] and G[i][k] and G[j][k]): continue
        ntr+=1; inter=None
        for p in range(n):
            six=[zz(i,j),zz(i,k),zz(j,k)]+[rat(DP[t//2,p]) for t in (i,j,k)]
            if comp(six): continue
            u=set()
            for x,y in itertools.combinations(six,2):
                v=normdiff(x,y); assert v!=0; u|=facs(v)
            inter=u if inter is None else inter&u
            if not inter: break
        if inter is None: gt+=1; gen3.add((i,j,k))
        else: SP3|=inter
    # generic max clique (pair) and with generic triples
    best=[0,0]
    def grow(cur,c,mode):
        best[mode]=max(best[mode],len(cur))
        for a_,v in enumerate(c):
            grow(cur+[v],[w for w in c[a_+1:] if G[v][w] and (mode==0 or all(tuple(sorted((u,v,w))) in gen3 for u in cur))],mode)
    grow([],list(range(m_)),0); grow([],list(range(m_)),1)
    print('triples',ntr,'generically tame',gt,'triple event factors',len(SP3),'generic off-axis clique: pair',best[0],'triple',best[1],flush=True)
    SP|=SP3
pts=[]
import math
def m(x): return mpf(x.mid().str(60,radius=False).strip('[]'))
for f in S|SP:
    for z,_ in PO[f].complex_roots():
        if LINE:
            if z.imag.contains(0) and (z.imag.rad()<1e-20): 
                x=m(z.real)
                if 0<x<1: pts.append((x,f))
        else:
            if abs(abs(complex(z))-1)<1e-12:
                an=(z.log().imag/(2*arb.pi())); x=m(an)
                if 0<x<hi+1e-13: pts.append((x,f))
pts.sort(); from mpmath import cospi,sinpi
def emit(fh,l,x):
    if LINE:
        c={'S':[-1,-x,0,x,1],'A':[-1,-x,x,1],'B':[0,x,2*x,1]}[KIND]; P=[(mpf(a),mpf(0)) for a in c]
    else: 
        P=[(mpf(0),mpf(0))]
        for s_,k in B:
            y=2*k*x+{1:0,-1:1,'w':mpf(2)/3,'W':-mpf(2)/3}[s_]; P.append((cospi(y),sinpi(y)))
    mn=min(abs(a[0]-b[0])+abs(a[1]-b[1]) for a,b in itertools.combinations(P,2))
    if mn<1e-14: return
    fh.write(f'{l} {len(P)} '+' '.join(nstr(c,36) for p in P for c in p)+'\n')
xs=[]
for x,f in pts:
    if not xs or x-xs[-1]>mpf(10)**-40: xs.append(x)
gaps=[b-a for a,b in zip(xs,xs[1:])]
print('special t',len(xs),'min gap',nstr(min(gaps),3),'smallest',nstr(xs[0],5),'largest',nstr(xs[-1],12))
with open(KIND+('' if not PL else f'.p{PL}')+'.in','w') as fh:
    for x in xs: emit(fh,'S:'+nstr(x,20),x)
    e=[mpf(0)]+xs+[mpf(hi)]
    for a,b in zip(e,e[1:]):
        if b-a>1e-30: emit(fh,'G:'+nstr((a+b)/2,20),(a+b)/2)
