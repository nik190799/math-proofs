# Second program for Lemma 10: finite real line sets without a good five (python3 line2.py 5 l5.txt) or without a good four (python3 line2.py 4 l4.txt).
import itertools as I, sys
from math import gcd
from functools import reduce
K=int(sys.argv[1]); out=sys.argv[2]
sub=lambda a,b:tuple(x-y for x,y in zip(a,b)); add=lambda a,b:tuple(x+y for x,y in zip(a,b))
def pos(v):
    for x in v:
        if x: return v if x>0 else tuple(-y for y in v)
    return v
def prim(v):
    g=reduce(gcd,v); return tuple(x//g for x in v) if g else v
def rainbow(Q):
    s=set()
    for a,b in I.combinations(Q,2):
        d=pos(sub(a,b))
        if d in s or not any(d): return False
        s.add(d)
    return True
def quotient(pts,rel):   # pts in Z^r, rel nonzero in Z^r -> Z^(r-1): eliminate coordinate j; (scaled by rel[j])
    j=next(i for i,x in enumerate(rel) if x); c=rel[j]
    return [tuple(p[i]*c-p[j]*rel[i] for i in range(len(rel)) if i!=j) for p in pts]
def lincoords(vs,basis):
    # integer vectors: coordinates in basis times common positive-or-not scalar det
    r=len(basis)
    if r==1: return [(v[0],) for v in vs], basis[0][0]
    if r==2:
        (a,b),(c,d)=basis; D=a*d-b*c
        return [(v[0]*d-v[1]*c, a*v[1]-b*v[0]) for v in vs],D
    a,b,c=basis
    cr=lambda u,v:(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]); dt=lambda u,v:sum(x*y for x,y in zip(u,v))
    bc,ca,ab=cr(b,c),cr(c,a),cr(a,b); D=dt(a,bc)
    return [(dt(v,bc),dt(v,ca),dt(v,ab)) for v in vs],D
def canon(pts,k):  # first k points are the marked R (rank>=2) ; rank1: set only
    r=len(pts[0])
    if r==1:
        w=sorted(p[0] for p in pts); g=reduce(gcd,[x-w[0] for x in w]); a=tuple((x-w[0])//g for x in w); b=tuple(a[-1]-x for x in reversed(a)); m=min(a,b)
        return ('Z',m)
    best=None
    for o in I.permutations(range(k)):
        v=[sub(pts[i],pts[o[0]]) for i in range(len(pts))]
        B=[v[o[1]]]
        for i in o[2:]:
            if len(B)==r: break
            t=B+[v[i]]
            if len(t)==2:
                if r==2: ind=t[0][0]*t[1][1]-t[0][1]*t[1][0]!=0
                else: ind=any(t[0][x]*t[1][y]-t[0][y]*t[1][x] for x,y in((0,1),(0,2),(1,2)))
            else: ind=lincoords([],t)[1]!=0
            if ind: B=t
        if len(B)<r: raise Exception
        c,D=lincoords(v,B)
        g=reduce(gcd,[x for q in c for x in q]+[D]); s=g if D>0 else -g
        c=[tuple(x//s for x in q) for q in c]; key=(D//s,tuple(c[i] for i in o),tuple(sorted(c[k:])))
        if best is None or key<best: best=key
    return ('G',)+best
def resolve(pts,k,res,seen):
    r=len(pts[0])
    if len(set(pts))<len(pts) or not rainbow(pts[:k]): return
    key=canon(pts,k)
    if key in seen: return
    seen.add(key)
    for Q in I.combinations(pts,K):
        if rainbow(Q):
            if r==1: return
            ds=[pos(sub(a,b)) for a,b in I.combinations(Q,2)]; rel=set()
            for a,b in I.combinations(ds,2): rel.add(prim(pos(sub(a,b)))); rel.add(prim(pos(add(a,b))))
            for v in rel:
                q=quotient(pts,v); resolve(q,k,res,seen)
            return
    res.setdefault(key,pts)
def forms(R):   # in doubled coordinates
    F=set()
    for a,b in I.combinations(R,2): F.add(tuple((x+y)//2 for x,y in zip(a,b)))
    for a in R:
        for b in R:
            for c in R:
                if b!=c: F.add(sub(add(a,b),c))
    return F
k=K-1; r=k-1
start=[tuple([0]*r)]+[tuple(int(i==j) for j in range(r)) for i in range(r)]
cur={canon(start,k):start}; m=k; dump=open(out,'w')
while cur:
    zs=[x for x in cur if x[0]=='Z']; gs={}
    for x in cur:
        if x[0]=='G': gs.setdefault(len(cur[x][0]),[]).append(x)
    print("size",m,"integer sets",len(zs),"marked parametric types by rank",{a:len(b) for a,b in gs.items()},flush=True)
    for z in zs: dump.write("Z %d %s\n"%(m,' '.join(map(str,z[1]))))
    for a in gs:
        for x in gs[a]: dump.write("G %d %s\n"%(m,repr(cur[x])))
    nx={}; seen=set()
    for key,pts in cur.items():
        if key[0]=='Z':
            p=[2*x for x in key[1]]; c=None
            for R in I.combinations(p,k):
                if rainbow([(x,) for x in R]):
                    f=forms([(x,) for x in R]); c=f if c is None else c&f
            for y in c:
                if y[0] in p: continue
                q=[(x,) for x in p]+[y]
                if any(rainbow(Q+(y,)) for Q in I.combinations(q[:-1],K-1)): continue
                nx.setdefault(canon(q,k),q)
        else:
            p=[tuple(2*x for x in v) for v in pts]
            for y in forms(p[:k]):
                if y in p: continue
                resolve(p+[y],k,nx,seen)
    cur=nx; m+=1
top=m-1
if (K,top) not in((5,11),(4,6)): sys.exit("NOT CLOSED")
print("CLOSED: a finite set on a line without a good %s has at most %d points"%({5:"five",4:"four"}[K],top))
