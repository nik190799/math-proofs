"""Checks for ../proof-cycles-two-groups.md (Python 3, standard library; exact except for the two constants).
Every cycle test is exact over the whole graph unless the line says 'from k start vertices'."""
import random, itertools, sys, math, time
rng=random.Random(36); T0=time.time(); fails=0
def report(name,ok):
    global fails; fails+=(not ok); print(("PASS " if ok else "FAIL ")+name+" [%.0fs]"%(time.time()-T0),flush=True)
def build(nL,nR,edges):
    A=[[] for _ in range(nL)]; B=[[] for _ in range(nR)]
    for x,y in edges: A[x].append(y); B[y].append(x)
    return A,B
def has_c4(A,B):
    for x in range(len(A)):
        seen=set()
        for y in A[x]:
            for z in B[y]:
                if z!=x:
                    if z in seen: return True
                    seen.add(z)
    return False
def has_c6(A,B):
    """exact: x0<x1,x2 ; need distinct y01,y12,y20"""
    for x0 in range(len(A)):
        mid={}
        for y in A[x0]:
            for z in B[y]:
                if z>x0: mid.setdefault(z,set()).add(y)
        for x1,Y1 in mid.items():
            for y in A[x1]:
                a=Y1-{y}
                if not a: continue
                for x2 in B[y]:
                    if x2>x1 and x2 in mid:
                        b=mid[x2]-{y}
                        if b and not(len(a)==1 and a==b): return True
    return False
def has_cyc(A,B,m,starts=None):
    """exact search of a simple cycle with 2m edges through a left start vertex (all if starts is None).
    meet in the middle: simple paths of length m from both sides"""
    n=len(A); G=[[n+y for y in s] for s in A]+[list(s) for s in B]
    for s in (range(n) if starts is None else starts):
        ends={}
        def rec(p):
            if len(p)==m+1: ends.setdefault(p[-1],[]).append(p[1:-1]); return
            for w in G[p[-1]]:
                if w not in p: rec(p+(w,))
        rec((s,))
        for L in ends.values():
            S=[frozenset(t) for t in L]
            for i in range(len(S)):
                for j in range(i):
                    if S[i].isdisjoint(S[j]): return True
    return False
# ---------- self test of the searchers ----------
def selftest():
    ok=True
    for t in range(300):
        a,b=rng.randint(3,6),rng.randint(3,6); E=[(x,y) for x in range(a) for y in range(b) if rng.random()<.4]
        A,B=build(a,b,E); S=set(E)
        br=any((p[0],r[0]) in S and (p[1],r[0]) in S and (p[1],r[1]) in S and (p[2],r[1]) in S and (p[2],r[2]) in S and (p[0],r[2]) in S
            for p in itertools.permutations(range(a),3) for r in itertools.permutations(range(b),3))
        ok&= br==has_c6(A,B)==has_cyc(A,B,3)
    return ok
report("searchers agree with brute force on 300 random graphs",selftest())
# ---------- Part 1 ----------
def part1(q,copies):
    P=list(itertools.product(range(q),repeat=3)); cl={}
    for i,x in enumerate(P):
        for j,y in enumerate(P):
            lab=((x[0]*y[0]-x[1]-y[1])%q,(x[0]*x[0]*y[0]-x[2]-y[2])%q)
            for c in range(copies): cl.setdefault(lab,[]).append((i,copies*j+c))
    return [build(q**3,copies*q**3,E) for E in cl.values()],sum(map(len,cl.values()))
for q in (2,3,5):
    C,e=part1(q,2)
    report(f"K_({q**3},{2*q**3}): {len(C)} colours, all {e} edges, no class has a C6",len(C)==q*q and e==2*q**6 and not any(has_c6(*g) for g in C))
C,e=part1(3,3); report("control: K_(27,81), lines tripled: every class HAS a C6",all(has_c6(*g) for g in C))
C,e=part1(3,2); A,B=C[0]; planted=False
hits=0
for t in range(50):
    x,y=rng.randrange(27),rng.randrange(54)
    if y in A[x]: continue
    A2=[list(s) for s in A];B2=[list(s) for s in B];A2[x].append(y);B2[y].append(x);hits+=has_c6(A2,B2)
report(f"control: one extra random edge in a class creates a C6 ({hits} of <=50 trials)",hits>0)
# ---------- Star rule: exhaustive over trees, multiplicities and orientations ----------
def star_exhaustive(c,rule=True):
    """all trees with c edges, all multiplicities 1..c-1, all orientations of stars; is there a C_2c?"""
    cnt=0
    for par in itertools.product(*[range(i) for i in range(1,c+1)]):
        E=[(par[i-1],i) for i in range(1,c+1)]; n=c+1; col=[0]*n
        for a,b in E: col[b]=1-col[a]
        for mu in itertools.product((1,c-1),repeat=n):
            H=[e for e in E if mu[e[0]]>1 and mu[e[1]]>1]
            for ori in (itertools.product((0,1),repeat=len(H)) if rule else [None]):
                o=dict(zip(H,ori)) if rule else {}
                L={};R={};ed=[]
                for (a,b) in E:
                    for i in range(mu[a]):
                        for j in range(mu[b]):
                            if (a,b) in o and (i if o[a,b]==0 else j)!=0: continue
                            u,v=((a,i),(b,j)) if col[a]==0 else ((b,j),(a,i))
                            ed.append((L.setdefault(u,len(L)),R.setdefault(v,len(R))))
                cnt+=1
                if has_cyc(*build(len(L),len(R),ed),c): return True,cnt
    return False,cnt
for c in (3,4):
    r,n=star_exhaustive(c); report(f"star rule C{2*c}: no cycle in {n} cases",not r)
    r,n=star_exhaustive(c,False); report(f"control C{2*c}: heavy classes joined completely: cycle found",r)
def star_random(c,n):
    for _ in range(n):   # random tree with <= c edges, multiplicities 1..c-1, random star orientation
        k=rng.randint(2,c); par=[rng.randrange(i) for i in range(1,k+1)]; col=[0]*(k+1); mu=[rng.randint(1,c-1) for _ in range(k+1)]
        L={};R={};ed=[]
        for i in range(1,k+1): col[i]=1-col[par[i-1]]
        for i in range(1,k+1):
            a,b=par[i-1],i; o=rng.randrange(2)
            for x in range(mu[a]):
                for y in range(mu[b]):
                    if mu[a]>1 and mu[b]>1 and (x if o else y)!=0: continue
                    u,v=((a,x),(b,y)) if col[a]==0 else ((b,y),(a,x)); ed.append((L.setdefault(u,len(L)),R.setdefault(v,len(R))))
        if has_cyc(*build(len(L),len(R),ed),c): return True
    return False
report("star rule C10, C12: 4000 random trees/multiplicities/orientations",not star_random(5,3000) and not star_random(6,1000))
# ---------- Part 2: placements ----------
def Bp(a,p,q): return (p[0],(p[1]+a)%q,p[2],p[3],(p[4]+2*a*p[2])%q)
def Bl(a,l,q): return (l[0],(l[1]-a)%q,(l[2]+a*l[0])%q,l[3],(l[4]+2*a*l[2]+a*a*l[0])%q)
def Tl(t,l,q): return (l[0],l[1],(l[2]-t)%q,(l[3]+t*l[0])%q,(l[4]-t*l[1])%q)
def nb3(p,y1,q): return (y1,(p[0]*y1-p[1])%q,(p[0]*p[0]*y1-p[2])%q)
def nb5(p,l1,q):
    l2=(p[0]*l1-p[1])%q; l3=(p[1]*l1-p[2])%q; l4=(p[2]*l1-p[3])%q
    return (l1,l2,l3,l4,(p[1]*l3-p[2]*l2-p[4])%q)
def lab3(x,y,q): return ((x[0]*y[0]-x[1]-y[1])%q,(x[0]**2*y[0]-x[2]-y[2])%q)
def lab5(x,y,q):
    A=(x[0]*y[0]-x[1]-y[1])%q; e=(x[2]+y[2]-(x[1]+A)*y[0])%q; k=((x[2]-e)*y[0]-x[3]-y[3])%q
    return (A,e,k,((x[1]+A)*y[2]-(x[2]-e)*y[1]-x[4]-y[4]-2*A*x[2]-e*(x[1]+A))%q)
def scheme(r,m,c):
    H=set(rng.sample(range(r),m)); L=[(i,f) for i in range(r) for f in range(c-1 if i in H else 1)]; rng.shuffle(L); return H,L
def placement(cyc,q,r,m,rule=True,over=0,m2=None):
    c=cyc//2; l=q//r; HA,SA=scheme(r,m,c); HB,SB=scheme(r,m if m2 is None else m2,c)
    if over: # control: one light right class gets c copies in all
        i=next(iter(HB)); SB=SB+[(i,99)]
    M,Mb=len(SA),len(SB); R=lambda:rng.randrange(q)
    u=[R() for _ in SA]; v=[R() for _ in SB]; z=[R() for _ in SA]; zz=[R() for _ in SB]; t,w=R(),R()
    F=range(q)
    if cyc==6:
        blk=[(a,b,d) for a in F for b in F for d in range(l)]
        fa=lambda a,x:(x[0],(x[1]+u[a])%q,x[2]+SA[a][0]*l)
        fb=lambda b,y:(y[0],(y[1]+v[b])%q,(y[2]+SB[b][0]*l+w)%q); nb=nb3; lab=lab3
        Lam=lambda a,b:((u[a]+v[b])%q,((SA[a][0]+SB[b][0])*l+w)%q)
    else:
        blk=[(a,b,d,e,f) for a in F for b in F for d in F for e in range(l) for f in F]
        fa=lambda a,x:Bp(u[a],(x[0],x[1],x[2],x[3]+SA[a][0]*l,(x[4]+z[a])%q),q)
        fb=lambda b,y:Bl(-v[b],Tl(t,(y[0],y[1],y[2],(y[3]+SB[b][0]*l+w)%q,(y[4]+zz[b])%q),q),q); nb=nb5; lab=lab5
        Lam=lambda a,b:((u[a]+v[b])%q,t,((SA[a][0]+SB[b][0])*l+w)%q,(z[a]+zz[b])%q)
    kept=lambda a,b: not(rule and SA[a][0] in HA and SB[b][0] in HB and SA[a][1]!=0)
    img={}; n=len(blk)
    for b in range(Mb):
        for j,y in enumerate(blk): img.setdefault(fb(b,y),[]).append((b,j))
    ed=[];labok=True
    for a in range(M):
        for i,x in enumerate(blk):
            p=fa(a,x)
            for y1 in F:
                for b,j in img.get(nb(p,y1,q),()):
                    if kept(a,b):
                        ed.append((a*n+i,b*n+j)); labok&= lab(x,blk[j],q)==Lam(a,b)
    # expected: for each kept block pair, the pairs with label Lam: count exactly when small
    h=sum(kept(a,b) for a in range(M) for b in range(Mb)); full=None
    if n<=200:
        full=sum(lab(x,y,q)==Lam(a,b) for a in range(M) for b in range(Mb) if kept(a,b) for x in blk for y in blk)
    return build(M*n,Mb*n,ed),h,labok and (full is None or full==len(ed)),M*n
for q,r,m in [(5,2,1),(5,4,1),(5,5,2),(7,3,1),(7,7,2),(4+7,5,1)]:
    ok=lo=hc=True
    for _ in range(3):
        (A,B),h,l_,N=placement(6,q,r,m); lo&=l_; hc&= h==r*r+2*r*m-m*m; ok&= not has_c6(A,B)
    (A,B),*_=placement(6,q,r,m,False) if m>1 or 1 else None
    bad=has_c6(A,B); (A,B),*_=placement(6,q,r,m,True,1); bad2=has_c6(A,B)
    report(f"C6 placement q={q} r={r} m={m} N={N}: no C6 in 3, labels=(3.2), h; controls no rule:{bad}, 3 copies:{bad2}",ok and lo and hc and bad and bad2)
for q,r,m in [(3,2,1),(3,3,1)]:
    (A,B),h,l_,N=placement(10,q,r,m); st=rng.sample([i for i in range(len(A)) if A[i]],25)
    good=not has_cyc(A,B,5,st)
    bad=False
    for _ in range(4):
        (A2,B2),*_=placement(10,q,r,m,False); s2=sorted(range(len(A2)),key=lambda i:-len(A2[i]))[:4]; bad|=has_cyc(A2,B2,5,s2)
        if bad: break
    report(f"C10 placement q={q} r={r} m={m} N={N}: no C10 from 25 start vertices, labels, h; control no rule: {bad}",good and l_ and h==r*r+6*r*m-3*m*m and bad)
for q,r,m,m2 in [(5,5,1,3),(7,7,1,5),(5,5,0,5)]:
    ok=True
    for _ in range(3):
        (A,B),h,l_,N=placement(6,q,r,m,m2=m2); ok&= l_ and h==r*r+r*(m+m2)-m*m2 and not has_c6(A,B)
    report(f"C6 unequal shares q={q} r={r} m={m},{m2}: no C6, labels, h",ok)
# ---------- packing hypotheses by complete enumeration ----------
def packing(q,r,m):
    """C6, all placements: degree of every (a,b,lam) and largest codegree"""
    from collections import Counter
    l=q//r; M=r+m; maps=[]
    for cmap in itertools.product(range(r),repeat=M):
        cnt=Counter(cmap)
        if len(cnt)==r and max(cnt.values())<=2:
            hv=[i for i in range(r) if cnt[i]==2]
            for f in itertools.product((0,1),repeat=m):
                first={i:[a for a in range(M) if cmap[a]==i][g] for i,g in zip(hv,f)}
                maps.append((cmap,first))
    deg=Counter(); cod=Counter()
    for (ca,fa) in maps:
        for (cb,fb) in maps:
            K=[(a,b) for a in range(M) for b in range(M) if not(ca[a] in fa and cb[b] in fb and fa[ca[a]]!=a)]
            for u in itertools.product(range(q),repeat=M):
                for v in itertools.product(range(q),repeat=M):
                    for w in range(q):
                        e=[(a,b,(u[a]+v[b])%q,((ca[a]+cb[b])*l+w)%q) for a,b in K]
                        deg.update(e); cod.update(itertools.combinations(e,2))
    s0=len(maps)**2; D=set(deg.values()); h=len(K)
    return len(deg)==M*M*q*q and len(D)==1 and D=={s0*h*q**(2*M-1)//(M*M)} and max(cod.values())<=s0*q**(2*M-2)
report("packing q=2 r=2 m=1: all degrees equal the formula, codegree bound",packing(2,2,1))
# ---------- constants ----------
f=lambda s:(1+2*s-s*s)**1.5/(1+s)**2; g=lambda s:(1+6*s-3*s*s)**1.25/(1+3*s)**1.5
a=max(range(10**5+1),key=lambda i:f(i/1e5))/1e5; b=max(range(10**5+1),key=lambda i:g(i/1e5))/1e5
print("constants",f(a),a,math.sqrt(5)-2,g(b),b,(math.sqrt(7)-2)/3)
report("constants 1.1033, 1.2349",abs(f(a)-1.10331)<1e-5 and abs(g(b)-1.2349)<1e-4)
# ---------- Part 3: shape (q,q^2) ----------
def fld(q):
    if q==2: nr=(1,1)      # t^2 = t+1
    elif q==3: nr=(2,0)    # t^2 = 2
    elif q==5: nr=(2,0)
    E=list(itertools.product(range(q),repeat=2))
    def mul(a,b): 
        c=a[1]*b[1]; return ((a[0]*b[0]+c*nr[0])%q,(a[0]*b[1]+a[1]*b[0]+c*nr[1])%q)
    def pw(a,n):
        r=(1,0)
        for _ in range(n): r=mul(r,a)
        return r
    N={a:pw(a,q+1) for a in E}; assert all(v[1]==0 for v in N.values())
    return E,{a:v[0] for a,v in N.items()}
def part3(q,dx,dy,iso=False,which=None):
    E,N=fld(q)
    if iso: N={a:a[0]*a[1]%q for a in E}
    X=[(a,x2,x3) for a in E for x2 in E for x3 in range(q)]; ix={x:i for i,x in enumerate(X)}
    Y=[(y1,y2,y3) for y1 in range(q) for y2 in E for y3 in range(q)]
    out=[];tot=0
    labs=[(l1,l2) for l1 in E for l2 in range(q)]
    if which: labs=rng.sample(labs,which)
    for l1,l2 in labs:
        ed=[]
        for j,y in enumerate(Y):
            for a in E:
                x=(a,tuple((y[0]*a[i]-y[1][i]-l1[i])%q for i in (0,1)),(y[0]*N[a]-y[2]-l2)%q)
                for s in range(dx):
                    for t in range(dy): ed.append((ix[x]*dx+s,j*dy+t))
        tot+=len(set(ed)); out.append(build(dx*len(X),dy*len(Y),ed))
    return out,tot
for q in (2,3):
    for dx,dy in ((2,1),(1,2)):
        C,t=part3(q,dx,dy,which=None); 
        report(f"(q,q^2) q={q} K_({dx*q**5},{dy*q**4}): {len(C)} of {q**3} classes, no C6"+", classes cover all pairs",not any(has_c6(*g) for g in C) and t==len(C)*2*q**6)
for q in (3,):   # at q=2 these controls cannot fire: a point has 2 lines, a line of F_2^3 has 2 points
    C,t=part3(q,1,1,True,1); report(f"control: isotropic form q={q}: has C6",has_c6(*C[0]))
    C,t=part3(q,1,3,False,1); C2,t=part3(q,3,1,False,1); report(f"control: 3 copies of lines / points q={q}: has C6",has_c6(*C[0]) and has_c6(*C2[0]))
# ---------- Part 3b: Hermitian shape (q^2,q^3), q=2 ----------
def herm(dx,dy,degenerate=False):
    mt=lambda a,b:0 if a*b==0 else (a+b-2)%3+1      # F_4 = {0,1,w,w^2} coded 0,1,2,3; addition = xor
    bar=lambda a:mt(a,a); V=list(itertools.product(range(4),repeat=3)); I=range(2 if degenerate else 3)
    def h(v,w):
        t=0
        for i in I: t^=mt(v[i],bar(w[i]))
        return t
    add=lambda v,w:tuple(a^b for a,b in zip(v,w))
    E=[(v,z) for v in V for z in range(4) if z^bar(z)==h(v,v)]; ix={g:i for i,g in enumerate(E)}
    mul=lambda g,k:(add(g[0],k[0]),g[1]^k[1]^h(g[0],k[0]))
    iso=[]
    for v in V:
        if any(v) and h(v,v)==0 and next(a for a in v if a)==1: iso.append(v)
    if degenerate: iso=iso[:9]
    fam=[[(tuple(mt(l,a) for a in w),0) for l in range(4)] for w in iso]
    w0=iso[0]; C=[g for g in E if h(g[0],w0)==0]
    lines={}; 
    for i in range(1,len(fam)):
        for g in E: lines.setdefault((i,frozenset(mul(g,a) for a in fam[i])),len(lines))
    cl=[]
    for c in C:
        ed=[(ix[mul(p,c)]*dx+s,j*dy+t) for (i,S),j in lines.items() for p in S for s in range(dx) for t in range(dy)]; cl.append(ed)
    pairs=len(set(e for ed in cl for e in ed))
    return len(iso),len(E),len(lines),len(C),pairs,[build(dx*len(E),dy*len(lines),ed) for ed in cl]
for dx,dy in ((1,2),(2,1)):
    a,p,l,c,pr,G=herm(dx,dy); report(f"Hermitian q=2: {a} members, K_({dx*p},{dy*l}), {c} classes, cover all pairs, no C6",(a,p,l,c)==(9,128,256,32) and pr==dx*p*dy*l and not any(has_c6(*g) for g in G))
report("control: degenerate form has C6",has_c6(*herm(1,1,True)[5][0]))
report("control: 3 copies has C6",has_c6(*herm(1,3)[5][0]))
print("FAILS",fails,"time %.0f"%(time.time()-T0))
print("PASS" if not fails else "FAIL")
sys.exit(1 if fails else 0)
