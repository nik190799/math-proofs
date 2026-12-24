#!/usr/bin/env python3
"""Exact finite checks for ../proof-cycles-6-10.md (standard library only). The proofs do not use them.
Prints PASS and exits with status 0 if everything holds.
Each 'fault' line plants a deliberate error and must report that it was detected."""
import random, itertools, sys, time
from fractions import Fraction as Fr
random.seed(1); t0=time.time()
ALL=[]
def say(name, ok): ALL.append(bool(ok)); print(f"[{time.time()-t0:5.1f}s] {'ok  ' if ok else 'FAIL'} {name}", flush=True)

# 1. five-variable identity (3.4), exact rationals
def E(y,swap=False):
    a=[]
    for i in range(5):
        p=Fr(1)
        for l in range(5):
            if l!=i: p*=y[i]-y[l]
        a.append(1/p)
    return sum(a[i]*a[j]*(y[j] if swap and (i,j)==(1,0) else y[i])*(y[i]-y[j])**2 for i in range(5) for j in range(i))
def P(y): return (y[0]-y[2])*(y[0]-y[3])*(y[1]-y[3])*(y[1]-y[4])*(y[2]-y[4])
S=[[Fr(v) for v in random.sample(range(-60,60),5)] for _ in range(400)]
say("identity (3.4), 400 random rational points", all(E(y)*P(y)==-1 for y in S))
say("fault: one factor y_i replaced by y_j", any(E(y,True)*P(y)!=-1 for y in S))

# 2. girth by breadth-first search. deleted-edge-free BFS from one root of each point orbit / all points
def hexa(q,bad=False):
    s=-1 if not bad else 1
    def lines(p):
        for t in range(q):
            l2=(p[0]*t-p[1])%q; l3=(p[1]*t-p[2])%q; l4=(p[2]*t-p[3])%q
            yield (t,l2,l3,l4,(p[1]*l3+s*p[2]*l2-p[4])%q)
    def points(l):
        for x in range(q):
            p2=(x*l[0]-l[1])%q; p3=(p2*l[0]-l[2])%q; p4=(p3*l[0]-l[3])%q
            yield (x,p2,p3,p4,(p2*l[2]+s*p3*l[1]-l[4])%q)
    return lines,points
def dgraph(q):
    lines=lambda p:((t,(p[0]*t-p[1])%q,(p[0]*p[0]*t-p[2])%q) for t in range(q))
    points=lambda l:((x,(x*l[0]-l[1])%q,(x*x*l[0]-l[2])%q) for x in range(q))
    return lines,points
def shortest(g,root,cap):
    lines,points=g; dist={(0,root):0}; par={(0,root):None}; fr=[(0,root)]; best=99
    while fr and 2*dist[fr[0]]+1<min(best,cap+1):
        nx=[]
        for v in fr:
            for w in (lines if v[0]==0 else points)(v[1]):
                w=(1-v[0],w)
                if w not in dist: dist[w]=dist[v]+1; par[w]=v; nx.append(w)
                elif w!=par[v]: best=min(best,dist[v]+dist[w]+1)
        fr=nx
    return best
for q in (2,3,5): 
    roots=itertools.product(range(q),repeat=5) if q<5 else [(0,)*5]
    g=min(shortest(hexa(q),r,12) for r in roots); say(f"H_{q}: no cycle of length <= 10 (found {g})", g>=12)
say("fault: + instead of - in (E5), q=3, gives a short cycle", min(shortest(hexa(3,True),r,12) for r in itertools.product(range(3),repeat=5))<12)
for q in (2,3,5,7):
    g=min(shortest(dgraph(q),r,8) for r in itertools.product(range(q),repeat=3)); say(f"D_{q}: no cycle of length <= 6 (found {g})", g>=8)

# 3. label formula (3.5) for the C10 placements, all pairs x,y, q=3
def Bp(a,p,q): return (p[0],(p[1]+a)%q,p[2],p[3],(p[4]+2*a*p[2])%q)
def Bl(a,l,q): return (l[0],(l[1]-a)%q,(l[2]+a*l[0])%q,l[3],(l[4]+2*a*l[2]+a*a*l[0])%q)
def Tl(e,l,q): return (l[0],l[1],(l[2]-e)%q,(l[3]+e*l[0])%q,(l[4]-e*l[1])%q)
def inc(p,l,q): return (l[1]+p[1]-p[0]*l[0])%q==0==(l[2]+p[2]-p[1]*l[0])%q==(l[3]+p[3]-p[2]*l[0])%q==(l[4]+p[4]-p[1]*l[2]+p[2]*l[1])%q
def lab(x,y,q):
    A=(x[0]*y[0]-x[1]-y[1])%q; e=(x[2]+y[2]-(x[1]+A)*y[0])%q; k=((x[2]-e)*y[0]-x[3]-y[3])%q
    return A,e,k,((x[1]+A)*y[2]-(x[2]-e)*y[1]-x[4]-y[4]-2*A*x[2]-e*(x[1]+A))%q
def labcheck(q,xs,ys,Bl=Bl):
    for _ in range(4):
        ua,ub,za,zb,e,ca,cb=[random.randrange(q) for _ in range(7)]
        im=[(y,Bl(-ub,Tl(e,(y[0],y[1],y[2],(y[3]+cb)%q,(y[4]+zb)%q),q),q)) for y in ys]
        for x in xs:
            X=Bp(ua,(x[0],x[1],x[2],(x[3]+ca)%q,(x[4]+za)%q),q)
            for y,Y in im:
                if inc(X,Y,q)!=(lab(x,y,q)==((ua+ub)%q,e,(ca+cb)%q,(za+zb)%q)): return False
    return True
F3=list(itertools.product(range(3),repeat=5))
say("label formula, all pairs, q=3", labcheck(3,F3,F3))
say("fault: a^2 l1 term dropped", not labcheck(3,F3,F3,lambda a,l,q:(l[0],(l[1]-a)%q,(l[2]+a*l[0])%q,l[3],(l[4]+2*a*l[2])%q)))

# 4. single colours: exact search for a cycle of length 2k through each listed root
def has_cycle(adj,k,roots):
    for r in roots:
        ends={}; stack=[(r,)]
        while stack:
            p=stack.pop()
            if len(p)==k+1:
                s=frozenset(p[1:-1]); L=ends.setdefault(p[-1],[])
                if any(not(s&o) for o in L): return True
                L.append(s); continue
            for w in adj[p[-1]]:
                if w not in p: stack.append(p+(w,))
    return False
def colour(kind,q,r,mult):
    l=q//r; dim=3 if kind=='C6' else 5; pts=[];lns={}
    Bk=[v for v in itertools.product(range(q),repeat=dim) if v[dim-1 if dim==3 else 3]<l]
    lines=(dgraph(q) if kind=='C6' else hexa(q))[0]; adj={}
    e,w=random.randrange(q),random.randrange(q)
    for b in range(mult):
        for c in range(r):
            u,z=random.randrange(q),random.randrange(q)
            for y in Bk:
                if dim==3: Y=(y[0],(y[1]+u)%q,(y[2]+c*l+w)%q)
                else: Y=Bl(-u,Tl(e,(y[0],y[1],y[2],(y[3]+c*l+w)%q,(y[4]+z)%q),q),q)
                lns.setdefault(Y,[]).append(('L',b,c,y))
    for c in range(r):
        u,z=random.randrange(q),random.randrange(q)
        for x in Bk:
            X=(x[0],(x[1]+u)%q,x[2]+c*l) if dim==3 else Bp(u,(x[0],x[1],x[2],x[3]+c*l,(x[4]+z)%q),q)
            v=('P',c,x); adj[v]=[m for L in lines(X) for m in lns.get(L,())]; pts.append(v)
            for m in adj[v]: adj.setdefault(m,[]).append(v)
    return adj,pts
for q,r in ((5,2),(7,2)):
    a,p=colour('C6',q,r,2); say(f"C6 colour class q={q}, r={r}: no C6 (all roots)", not has_cycle(a,3,p))
a,p=colour('C6',5,2,3); say("fault: three copies of a line give a C6", has_cycle(a,3,p))
a,p=colour('C10',5,2,4); say("C10 colour class q=5, r=2: no C10 through 40 random roots (partial)", not has_cycle(a,5,random.sample(p,40)))
a,p=colour('C10',5,2,5); say("fault: five copies of a line give a C10", has_cycle(a,5,p[:200]))

# 5. Section 5, q=8, p=2: F_8 = F_2[t]/(t^3+t+1)
def mul(a,b):
    r=0
    for i in range(3):
        if b>>i&1: r^=a<<i
    for i in (4,3):
        if r>>i&1: r^=0b1011<<(i-3)
    return r
M=[[mul(a,b) for b in range(8)] for a in range(8)]; p2=[M[a][a] for a in range(8)]; p4=[p2[p2[a]] for a in range(8)]
def f(x,y): return (x[1]^p2[y[2]]^M[p2[x[0]]][y[0]], x[2]^p4[y[1]]^M[p4[x[0]]][y[0]])
F8=list(itertools.product(range(8),repeat=3))
say("swap identity, all pairs, q=8", all(f(y,x)==(p2[f(x,y)[1]],p4[f(x,y)[0]]) for x in F8 for y in F8))
def polar(r,m,fault=False):          # T = span of the low bits, index r; cosets c*|T|
    T=8//r; co=list(range(r)); random.shuffle(co); dbl=co[:m]; c=co+dbl; adj={}; V=[]
    for a in range(r+m):
        u,s=random.randrange(8),random.randrange(T)
        V+=[(a,(x1,x2^u,x3^s^(c[a]*T))) for x1 in range(8) for x2 in range(8) for x3 in range(T)]
    def kept(a,b):
        if c[a]==c[b]: return False
        if c[a] in dbl and c[b] in dbl and not fault:
            f0=a if dbl.index(c[a])<dbl.index(c[b]) else b; return f0<r   # copy with index < r is "first"
        return True
    at={}
    for v in V: at.setdefault(v[1],[]).append(v)
    nb={X:[Y for Y in F8 if f(X,Y)==(0,0)] for X in F8}
    return {v:[w for Y in nb[v[1]] for w in at.get(Y,()) if kept(v[0],w[0])] for v in V}
for r,m in ((2,1),(4,1),(4,2),(4,4)):
    a=polar(r,m); say(f"Section 5 colour class q=8, r={r}, m={m}: no C6 (all roots)", not has_cycle(a,3,list(a)))
a=polar(4,2,True); say("fault: all pairs between double cosets kept gives a C6", has_cycle(a,3,list(a)))
deg={}
for cc in itertools.product(range(2),repeat=3):
    if len(set(cc))<2: continue
    for s in itertools.product(range(4),repeat=3):
        s=[s[i]^(4*cc[i]) for i in range(3)]
        for u in itertools.product(range(8),repeat=3):
            for a,b in ((0,1),(0,2),(1,2)):
                if cc[a]!=cc[b]:
                    k=(a,b,u[a]^p2[s[b]],s[a]^p4[u[b]]); deg[k]=deg.get(k,0)+2   # 2 = choices of "first"
say(f"Section 5 degrees q=8, r=2, m=1: {len(deg)} triples, values {set(deg.values())}", len(deg)==192 and set(deg.values())=={4096})

# 6. constants
g=lambda s:(1+2*s-s*s)**1.5/(1+s)**2; s=5**.5-2
say("constants 8/9, 1.10331, 1.20339", abs(3*(4/9)**1.5-8/9)<1e-12 and abs(g(s)-(6*s)**1.5/(5**.5-1)**2)<1e-12 and max(g(i/1e4) for i in range(10001))<=g(s)+1e-12 and abs(5*(8/25)**1.25-2**3.75/5**1.5)<1e-12)
print("PASS" if all(ALL) else "FAIL")
sys.exit(0 if all(ALL) else 1)
