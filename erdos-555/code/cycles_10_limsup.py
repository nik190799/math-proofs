# Checks for ../proof-cycles-10-limsup.md. Python 3, standard library, exact. "FAULT" lines are planted errors and must be detected.
import itertools, random, sys, time
from fractions import Fraction as Fr
from collections import Counter
ok=True
def rep(name,good):
    global ok; ok&=bool(good); print(('PASS ' if good else 'FAIL ')+name,flush=True)
R=random.Random(1)
# ---------- fields F_{3^n}: q=3 and q=27 (t^3=t-1... irreducible t^3-t+1)
class Fld:
    def __init__(s,n):
        s.q=q=3**n; dig=lambda a:[a//3**i%3 for i in range(n)]
        enc=lambda d:sum(x*3**i for i,x in enumerate(d))
        s.add=[[enc([(x+y)%3 for x,y in zip(dig(a),dig(b))]) for b in range(q)] for a in range(q)]
        s.neg=[enc([-x%3 for x in dig(a)]) for a in range(q)]
        def mul(a,b):
            c=[0]*(2*n)
            for i,x in enumerate(dig(a)):
                for j,y in enumerate(dig(b)): c[i+j]=(c[i+j]+x*y)%3
            for k in range(2*n-1,n-1,-1):      # n=3: t^3 = t-1
                if c[k]: assert n==3; c[k-2]=(c[k-2]+c[k])%3; c[k-3]=(c[k-3]-c[k])%3; c[k]=0
            return enc(c[:n])
        s.mul=[[mul(a,b) for b in range(q)] for a in range(q)]
        assert all(s.mul[a][b] for a in range(1,q) for b in range(1,q))
        s.p=3**((n-1)//2)
    def pw(s,a,k):
        r=1
        for _ in range(k): r=s.mul[r][a]
        return r
def mk(n):
    f=Fld(n); f.P=[f.pw(a,f.p) for a in range(f.q)]; f.T=[f.pw(a,3*f.p) for a in range(f.q)]; f.S=[f.mul[a][a] for a in range(f.q)]
    assert all(f.T[f.P[a]]==a for a in range(f.q)); return f
F3,F27=mk(1),mk(3)
def psi(f,x,y,fault=0):
    A,M,N,P,T,S=f.add,f.mul,f.neg,f.P,f.T,f.S
    a=P[y[0]]; b=T[y[0]]; x1=x[0]
    s=lambda u,v,w:A[A[u][v]][N[w]]
    return (s(x[1],P[y[3]],M[x1][a]), s(x[2],P[y[4]],M[x1][S[a]]),
            s(x[3],T[y[1]],M[x1][b]), s(x[4],T[y[2]],M[S[x1]][b] if not fault else M[x1][b]))
sw=lambda f,l:(f.P[l[2]],f.P[l[3]],f.T[l[0]],f.T[l[1]])
pts=list(itertools.product(range(3),repeat=5))
# 1 swap
rep('swap identity, all 243^2 pairs, q=3',all(psi(F3,y,x)==sw(F3,psi(F3,x,y)) for x in pts for y in pts))
rv=lambda:tuple(R.randrange(27) for _ in range(5))
rep('swap identity, 20000 random pairs, q=27',all(psi(F27,y,x)==sw(F27,psi(F27,x,y)) for x,y in ((rv(),rv()) for _ in range(20000))))
rep('FAULT (x1 for x1^2 in 4th coordinate) breaks swap',not all(psi(F27,y,x,1)==sw(F27,psi(F27,x,y,1)) for x,y in ((rv(),rv()) for _ in range(200))))
# 2 exactly one d in D
def tr(x,d): return (x[0],)+tuple((a+b)%3 for a,b in zip(x[1:],d))
D=list(itertools.product(range(3),repeat=4))
rep('exactly one d in D with psi(x+d,y)=0, all pairs q=3',all(sum(psi(F3,tr(x,d),y)==(0,0,0,0) for d in D)==1 for x in pts for y in pts) and
    all(psi(F3,tr(x,d),y)==tuple((a+b)%3 for a,b in zip(psi(F3,x,y),d)) for x in pts for y in pts for d in ((1,2,0,1),)))
# 3 uniform labels: x-blocks {x: x2 in TT}, TT={0}, r=3. shifts d_a in coset sa+T, d_b in sb+T
def labcount(Tset,sa,sb,x,y):
    ds=[d for d in D if tuple(d) in Tset]
    plus=lambda d,s:tuple((u+v)%3 for u,v in zip(d,s))
    return Counter(psi(F3,tr(x,plus(d,sa)),tr(y,plus(e,sb))) for d in ds for e in ds)
T1={d for d in D if d[0]==0}                 # T = {second coordinate in TT}
T2={d for d in D if d[0]==0 and d[2]==0}     # swap-invariant: theta(T)=T, T.theta(T)!=D
good=True
for x in pts:                                 # all 243 points, against 3 random y; all 9 coset pairs for x[0]==1
    for y in R.sample(pts,1):
        s=[(i,0,0,0) for i in range(3)]
        for sa,sb in ([(R.choice(s),R.choice(s))]):
            c=labcount(T1,sa,sb,x,y); good&=(len(c)==81 and set(c.values())=={9})
rep('labels uniform over D: 243 points x, T={x2 in TT}: each of 81 labels 9 times',good)
c=labcount(T2,(0,0,0,0),(1,0,0,0),pts[5],pts[100])
rep('FAULT (swap-invariant T) labels not uniform: only %d of 81 labels occur'%len(c),len(c)<81)
# 4 identity E*Pi=-2
def EPi(y,fault=0):
    a=[]
    for i in range(5):
        z=Fr(1)
        for l in range(5):
            if l!=i: z/=y[i]-y[l]
        a.append(z)
    E=sum(a[i]*a[j]*(y[i]-y[j])**(3-fault) for i in range(5) for j in range(i))
    return E*(y[0]-y[2])*(y[0]-y[3])*(y[1]-y[3])*(y[1]-y[4])*(y[2]-y[4])
S=[[Fr(R.randrange(-99,99),R.randrange(1,9)) for _ in range(5)] for _ in range(300)]; S=[y for y in S if len(set(y))==5]
rep('identity E*Pi=-2 at %d rational points'%len(S),all(EPi(y)==-2 for y in S))
rep('FAULT (exponent 2) breaks identity',not all(EPi(y,1)==-2 for y in S))
# 5 cycles. generic exact search for a C_{2k}
def cyc(A,k,verts=None):          # cycle of length 2k through some v, others > v if verts is None
    for v in (range(len(A)) if verts is None else verts):
        st=[(v,)]
        for _ in range(k): st=[s+(w,) for s in st for w in A[s[-1]] if (w>v or verts is not None) and w not in s]
        P={}
        for s in st: P.setdefault(s[-1],set()).add(frozenset(s[1:-1]))
        for L in P.values():
            L=list(L)
            for i in range(len(L)):
                for j in range(i):
                    if not L[i]&L[j]: return True
    return False
def girthcount(A,n):               # is there a cycle of odd length n?
    for v in range(len(A)):
        st=[(v,)]
        for _ in range(n-1): st=[s+(w,) for s in st for w in A[s[-1]] if w>v and w not in s]
        if any(v in A[s[-1]] for s in st): return True
    return False
ix={p:i for i,p in enumerate(pts)}
G0=[{ix[y] for y in pts if y!=x and psi(F3,x,y)==(0,0,0,0)} for x in pts]
ab=sum(psi(F3,x,x)==(0,0,0,0) for x in pts)
print('polarity graph q=3: degrees',Counter(map(len,G0)),'absolute points',ab)
bip=[set() for _ in range(486)]
for x in pts:
    for y in pts:
        if psi(F3,x,y)==(0,0,0,0): bip[ix[x]].add(243+ix[y]); bip[243+ix[y]].add(ix[x])
rep('bipartite graph q=3: no C4,C6,C8,C10',not any(cyc(bip,k) for k in (2,3,4,5)))
rep('polarity graph q=3: no C3,C5 and no C4,C6,C8,C10',not girthcount(G0,3) and not girthcount(G0,5) and not any(cyc(G0,k) for k in (2,3,4,5)))
print('info: polarity graph q=3 has C7:',girthcount(G0,7),' C9:',girthcount(G0,9))
# 6 G(pi), q=3, r=3, TT={0}
def scheme(r,m,mult=4):
    cos=list(range(r)); R.shuffle(cos); quad=cos[:m]          # list order = linear order
    bl=[c for c in range(r) for _ in range(mult if c in quad else 1)]; R.shuffle(bl)
    M=len(bl); first={c:R.choice([a for a in range(M) if bl[a]==c]) for c in quad}
    kept=set()
    for a in range(M):
        for b in range(M):
            ca,cb=bl[a],bl[b]
            if ca==cb: continue
            if ca in quad and cb in quad:
                if quad.index(ca)<quad.index(cb) and a==first[ca]: kept.add((min(a,b),max(a,b)))
            elif a<b: kept.add((a,b))
    return bl,quad,first,kept
def build(r,m,fault=None):
    bl,quad,first,kept=scheme(r,m,5 if fault=='five' else 4); M=len(bl)
    if fault!='five': assert len(kept)==(r*r+6*r*m-3*m*m-r-3*m)//2 and M==r+3*m
    if fault=='all': kept={(a,b) for a in range(M) for b in range(a+1,M) if bl[a]!=bl[b]}
    if fault=='same': kept|={(a,b) for a in range(M) for b in range(a+1,M) if bl[a]==bl[b]}
    sh=[(bl[a],R.randrange(3),R.randrange(3),R.randrange(3)) for a in range(M)]
    base=[p for p in pts if p[1]==0]; V=[(a,p) for a in range(M) for p in base]
    im={}
    for i,(a,p) in enumerate(V): im.setdefault(tr(p,sh[a]),[]).append(i)
    A=[set() for _ in V]
    for X in pts:
        for j in list(G0[ix[X]])+([ix[X]] if fault=='same' and psi(F3,X,X)==(0,0,0,0) else []):
            for u in im.get(X,[]):
                for w in im.get(pts[j],[]):
                    a,b=V[u][0],V[w][0]
                    if u!=w and (min(a,b),max(a,b)) in kept: A[u].add(w); A[w].add(u)
    # formula (labels) against the images, all edges
    lam={}
    for a,b in kept:
        s,t=sh[a],sh[b]; lam[a,b]=tuple((s[i]+t[(i+2)%4])%3 for i in range(4))
    if fault is None:
        for (i,(a,x)),(j,(b,y)) in itertools.product(enumerate(V),repeat=2):
            if a<b and (a,b) in kept: assert (tuple(-c%3 for c in psi(F3,x,y))==lam[a,b])==(j in A[i])
    return A
for m in (1,2,3):
    rep('G(pi) q=3 r=3 m=%d: labels match edges, no C10 (whole graph, 3 random placements)'%m,not any(cyc(build(3,m),5) for _ in range(3)))
rep('FAULT (all pairs between quadruple cosets kept) gives C10',cyc(build(3,2,'all'),5))
# (five clones would allow a C10, but it needs a centre with 5 different neighbours, so it cannot appear at q=3)
# 7 (C1),(C2) as ranks over F_3 (q=3, twists trivial): unknowns (u,v,w) of 4 blocks, sigma fixed
def rank(rows):
    rows=[r[:] for r in rows]; rk=0
    for c in range(len(rows[0])):
        pv=next((i for i in range(rk,len(rows)) if rows[i][c]),None)
        if pv is None: continue
        rows[rk],rows[pv]=rows[pv],rows[rk]; iv=rows[rk][c]
        rows[rk]=[x*iv%3 for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]: k=rows[i][c]; rows[i]=[(x-k*z)%3 for x,z in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def eqs(a,b):    # shifts (sigma,u,v,w)=coordinates 0..3; Lambda_i = s_a[i]+s_b[i+2]; sigma dropped
    out=[]
    for i in range(4):
        r=[0]*12
        for bl,co in ((a,i),(b,(i+2)%4)):
            if co: r[3*bl+co-1]=1
        out.append(r)
    return out
pr=list(itertools.combinations(range(4),2))
rep('one pair: 4 independent conditions for every sigma (all degrees equal)',all(rank(eqs(*e))==4 for e in pr))
rk={(e,f):rank(eqs(*e)+eqs(*f)) for e in pr for f in pr if e<f}
rep('two pairs: at least 6 independent conditions (codegree <= const*D/q^2); ranks %s'%Counter(rk.values()),min(rk.values())>=6)
# 8 constant
s=(7**.5-2)/3; val=lambda s:(1+6*s-3*s*s)**1.25/(1+3*s)**1.5
print('s*=%.6f value=%.8f closed form=%.8f grid max=%.8f'%(s,val(s),(10*(7**.5-2)/3)**1.25/(7**.5-1)**1.5,max(val(i/1e5) for i in range(100001))))
rep('constant',abs(val(s)-(10*(7**.5-2)/3)**1.25/(7**.5-1)**1.5)<1e-12 and val(s)>1.2348)
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
