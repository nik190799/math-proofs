# usage: rigid_arc.py T0,T1,T2,T3,T4
# Base points q^T on the unit circle about O, q=e^{it}, 0<L t<pi. For EVERY t: upper bound for the number of points z,
# other than O and the base points, that are tame with every base triple having three different chords.
# Unknown (U,w,wb), U=|w|^2+1; every condition is linear in (U,w,wb) with coefficients in Z[q].
import sys,time
from flint import fmpz_poly as P, acb, arb, ctx
from itertools import combinations
ctx.prec=300
T=tuple(int(x) for x in sys.argv[1].split(',')); n=len(T); L=T[-1]
pi=arb.pi(); t0=time.time()
say=lambda *a: print("[%5.0f]"%(time.time()-t0),*a,flush=True)
tri=[t for t in combinations(range(n),3) if T[t[1]]-T[t[0]]!=T[t[2]]-T[t[1]]]
av=[sorted({abs(T[a]-T[b]) for t in tri if i in t for a,b in combinations(t,2)}) for i in range(n)]
at=[('c',i,m) for i in range(n) for m in av[i]]+[('x',s,0) for s in sorted({T[i]+T[j] for i,j in combinations(range(n),2)})]
N=len(at)
gaps={t:{T[t[1]]-T[t[0]],T[t[2]]-T[t[1]],T[t[2]]-T[t[0]]} for t in tri}
def hits(a,t):  # does atom a settle the unequal triple t?
    if a[0]=='c': return a[1] in t and a[2] in gaps[t]
    return any(T[i]+T[j]==a[1] for i,j in combinations(t,2))
HIT=[frozenset(k for k,t in enumerate(tri) if hits(a,t)) for a in at]; ALL=len(tri)
assert all(len(h)<ALL for h in HIT)       # no single atom serves all triples
def good(A):
    s=set()
    for a in A: s|=HIT[a]
    return len(s)==ALL
def mono(e): return P([0]*e+[1])
def row(a):  # U*r0 + w*r1 + wb*r2 = r3
    if a[0]=='c':
        t,m=T[a[1]],a[2]; return (mono(t+L),-mono(L),-mono(2*t+L),2*mono(t+L)-mono(t+L+m)-mono(t+L-m))
    return (P([0]),P([1]),-mono(a[1]),P([0]))
rows=[row(a) for a in at]
BASE=[(2*mono(t),mono(2*t),P([1]),mono(t)) for t in T]+[(P([1]),P([0]),P([0]),P([1]))]   # homogeneous (D1,D2,D3,D): points q^t, and O
def minors(x,y,z):
    m=lambda a,b:y[a]*z[b]-y[b]*z[a]
    m01,m02,m12,m03,m13,m23=m(0,1),m(0,2),m(1,2),m(0,3),m(1,3),m(2,3)
    D=x[0]*m12-x[1]*m02+x[2]*m01
    D1=x[3]*m12-x[1]*(-m23)+x[2]*(-m13)     # col0 -> col3
    D2=x[0]*(-m23)-x[3]*m02+x[2]*m03
    D3=x[0]*m13-x[1]*m03+x[3]*m01
    return D1,D2,D3,D
def res(c,pt): r=rows[c]; return r[0]*pt[0]+r[1]*pt[1]+r[2]*pt[2]-r[3]*pt[3]
X=[k for k in combinations(range(N),3)]
MIN={}; special={}; gen_id=[]
def addfac(p):
    if p==0 or p.degree()<1: return
    for f,_ in p.factor()[1]: special[str(f)]=f
seenQ=set()
for k in X:
    M=minors(*[rows[i] for i in k]); Q=M[1]*M[2]-(M[0]-M[3])*M[3]
    if Q==0:
        gen_id.append((k,M))
        for p in (M if M[3]==0 else M[3:]): addfac(p)
    else:
        s=str(Q)
        if s not in seenQ: seenQ.add(s); addfac(Q)
say("shape",T,"atoms",N,"triples",len(X),"identities",len(gen_id),"distinct Q",len(seenQ),"factors",len(special))
def structure(zero,tr):
    """zero(poly)->bool exact vanishing. Returns rational points {A:pt} incl. base points/O flagged, and rank-2 flats."""
    rat={}
    for b,pt in enumerate(BASE): rat[('base',b)]=(frozenset(c for c in range(N) if zero(res(c,pt))),pt)
    bases={v[0] for v in rat.values()}
    pts={}; seen=set()
    for k,M in tr:
        if zero(M[3]): continue
        if any(set(k)<=A for A in seen) : continue     # rank 3 inside A => same point
        A=frozenset(c for c in range(N) if zero(res(c,M))); seen.add(A)
        if A in bases: continue
        pts[A]=M
    seen_all=seen|bases
    flats=set()
    lin={}
    for k,M in tr:
        if all(zero(m) for m in M):
            for a,b in combinations(k,2): lin.setdefault((a,b),set()).update(k)
    for a,b in combinations(range(N),2):
        A,B=at[a],at[b]
        if A[0]=='x': continue                          # two axes: only O
        if B[0]=='c' and A[1]==B[1]: continue           # two radii at one centre (radii differ as span<180)
        F=frozenset(lin.get((a,b),{a,b}))
        if sum(at[c][0]=='x' for c in F)>1: continue
        if good(F): flats.add(F)
    out=[]
    for F in flats:
        on=[('b',rat[k][1]) for k in rat if F<=rat[k][0]]+[('r',pts[A]) for A in pts if F<=A]
        if len(on)<2: out.append((sorted(F),on))
    return {A:M for A,M in pts.items() if good(A)},out
# ---------- generic family over Q(q)
gp,gf=structure(lambda p:p==0,gen_id)
allg=[M for M in {frozenset(c for c in range(N) if res(c,M)==0):M for k,M in gen_id if M[3]!=0}.values()]
for M in allg:
    for c in range(N): addfac(res(c,M))
num=lambda pts,fl: len(pts)+sum(1 if on else 2 for F,on in fl)   # a pencil with one known point has one further point, otherwise two
G=num(gp,gf); say("generic t: at most",G,"points")
# ---------- real points.  A solution (U,w,wb) belongs to a point only if wb is the conjugate of w; two conditions have
# 2, 1 or 0 common points according to the sign of a discriminant.  Decided with certified balls; a double point needs an exact zero.
c2=lambda k: mono(6*L+k)+mono(6*L-k)          # q^{6L} * 2cos(kt)
one=mono(6*L)
def disc(a,b):   # polynomial q^{e}*(positive multiple of the discriminant); returns (poly,e)
    if b[0]=='x': a,b=b,a
    if a[0]=='x': return 6*one-4*c2(b[2])+c2(2*T[b[1]]-a[1]),6*L          # 2(4 r^2 - 4 dist^2) = 6-8cos(mt)+2cos((2T-s)t)
    d,r,s=[2*one-c2(k) for k in (T[a[1]]-T[b[1]],a[2],b[2])]                 # squared distance of the centres, squared radii
    return 4*d*r-(d+r-s)**2,12*L
def real_num(pts,fl,q,zero):
    n=0
    for M in pts.values():
        D=M[3](q); w=M[1](q)/D; wb=M[2](q)/D
        if (wb-w.conjugate()).contains(0): n+=1                             # otherwise certainly not a point
    for F,on in fl:
        p,e=disc(at[F[0]],at[F[1]])
        if zero(p): n+=0 if on else 1; continue                            # tangent: the only common point
        v=(p(q)/q**e).real
        if not v<0: n+=1 if on else 2
    return n
def capped(pts,fl,q=None,zero=None):
    # upper bound for |S - P - {O}| if no line contains four points of S: the bisector of sum s passes through O, and through
    # p_T if 2T = s; so it holds at most 2, respectively 1, of the points z. Different sums are different lines through O.
    cnt={}; free=0
    for A,M in pts.items():
        if q is not None and real_num({A:M},[],q,zero)==0: continue
        x=[at[c][1] for c in A if at[c][0]=='x']; assert len(x)<=1
        if x: cnt[x[0]]=cnt.get(x[0],0)+1
        else: free+=1
    for F,on in fl:
        k=(1 if on else 2) if q is None else real_num({},[(F,on)],q,zero)
        x=[at[c][1] for c in F if at[c][0]=='x']; assert len(x)<=1
        if x: cnt[x[0]]=cnt.get(x[0],0)+k
        else: free+=k
    return free+sum(min(k,1 if s%2==0 and s//2 in T else 2) for s,k in cnt.items()), free, cnt
GC=capped(gp,gf); say("generic t, no four on a line:",GC)
best=[]; ang=0; sharp=[]; cap=[]
for f in special.values():
    rs=[]
    for r,_ in f.complex_roots():
        r=acb(r)
        if (abs(r)-1).contains(0) and r.imag>0 and not (r.log().imag*L-pi)>=0: rs.append(r)
    if divmod(P([1]+[0]*(L-1)+[1]),f)[1]==0:                      # q^L=-1 at the end L t=pi of the range, which is not in it
        rs=[r for r in rs if not (r.log().imag*L-pi).contains(0)]
    if not rs: continue
    ang+=len(rs); q=rs[0]; rn=[tuple(c(q) for c in r) for r in rows]
    def zero(p):          # exact: ball test first, then divisibility by f
        if p==0: return True
        if not p(q).contains(0): return False
        return divmod(p*(f.leading_coefficient()**max(0,p.degree()-f.degree()+1)),f)[1]==0
    tr=[]
    for k in X:
        M=minors(*[rn[i] for i in k])
        if not (M[1]*M[2]-(M[0]-M[3])*M[3]).contains(0): continue
        M=minors(*[rows[i] for i in k])
        if zero(M[1]*M[2]-(M[0]-M[3])*M[3]): tr.append((k,M))
    st=structure(zero,tr); sharp+=[(real_num(*st,r,zero),round(float((r.log().imag*180/pi).mid()),4)) for r in rs]
    cap+=[(capped(*st,r,zero),round(float((r.log().imag*180/pi).mid()),4)) for r in rs]
    best.append((num(*st),[round(float((r.log().imag*180/pi).mid()),4) for r in rs]))
best.sort(reverse=True)
say("special t:",ang,"angles; largest counts (points, degrees):",best[:4])
sharp.sort(reverse=True); print("REAL points at special t: largest counts (points, degrees):",sharp[:4])
cap.sort(key=lambda c:-c[0][0]); print("no four on a line, special t:",cap[:3]); mc=max(GC[0],cap[0][0][0]); print("RESULT if no line contains four points of S:",mc,"further points, |S| <=",6+mc)
m=max(G,sharp[0][0])
print("RESULT",T,"at most",m,"further points for every t (",max(G,best[0][0]),"without the reality test ), so |S| <=",6+m,flush=True)
