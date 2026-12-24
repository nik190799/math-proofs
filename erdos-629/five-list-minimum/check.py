#!/usr/bin/env python3
"""Exact checker: Omega_S = min_{P_5} Psi = c* = min_{0<=p<=1/4} q(p).
Standard library only, integers and Fractions only.  Usage: python3 check.py [certdir]"""
import sys
if sys.flags.optimize or not __debug__: raise SystemExit('REFUSED: do not run with -O')
import itertools, json, gzip, os, re, time
from fractions import Fraction as Fr
from math import lcm
T0=time.time()
class Bad(Exception): pass
def need(c,msg):
    if c is not True: raise Bad(msg)
def nofloat(s): raise Bad('float or non-finite number in certificate: '+s)
def integer(s):
    need(type(s) is str and re.fullmatch(r'-?[0-9]+',s) is not None,'entry is not an integer string'); return int(s)
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
CERT=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'certs')
V=range(5); FULL=frozenset(V); PERMS=list(itertools.permutations(V))
# ---------- 1. supports, minimal covers, maximal families
SUP=[frozenset(c) for k in (1,2,3) for c in itertools.combinations(V,k)]
NONS=[S for S in SUP if len(S)>1]
def covers(P): return frozenset().union(*P)==FULL
MINC=[P for k in range(1,6) for P in itertools.combinations(SUP,k)
      if covers(P) and not any(covers(P[:j]+P[j+1:]) for j in range(k))]   # >5 members impossible: private points
need([sum(len(P)==k for P in MINC) for k in range(1,6)]==[0,25,305,65,1],'cover counts')
need(all(len(S)>1 for P in MINC if len(P)==2 for S in P),'a singleton in a 2-cover')
FAMS=[]
def bk(R,P,X):
    if not P and not X: FAMS.append(frozenset(R)); return
    for v in sorted(P,key=sorted):
        ok=lambda u:u!=v and (u|v)!=FULL
        bk(R|{v},{u for u in P if ok(u)},{u for u in X if ok(u)}); P=P-{v}; X=X|{v}
bk(set(),set(NONS),set())
need(len(FAMS)==76 and len(set(FAMS))==76 and all(len(F)==10 for F in FAMS),'76 families of size 10')
# ---------- polynomials: dict exponent tuple -> int/Fraction
n=10; Z=(0,)*n
def addto(a,b,c=1):
    for k,v in b.items():
        t=a.get(k,0)+c*v
        if t: a[k]=t
        else: a.pop(k,None)
    return a
def mul(a,b):
    r={}
    for k1,v1 in a.items():
        for k2,v2 in b.items():
            k=tuple([x+y for x,y in zip(k1,k2)]); r[k]=r.get(k,0)+v1*v2
    return {k:v for k,v in r.items() if v}
def var(j): return {tuple(int(t==j) for t in range(n)):1}
def act(p,ep):              # substitute x_j -> x_{ep[j]}
    r={}
    for e,c in p.items():
        t=[0]*n
        for j in range(n): t[ep[j]]=e[j]
        r[tuple(t)]=c
    return r
def family(fam):
    fi={S:j for j,S in enumerate(fam)}; s=[{Z:1} for _ in V]
    for j,S in enumerate(fam):
        for i in S: addto(s[i],var(j),-1)
    allowed=set(fam)|{frozenset([i]) for i in V}; f={}
    for P in MINC:
        if all(S in allowed for S in P):
            need(len(P)>=3,'2-cover inside a family')
            t={Z:1}
            for S in P: t=mul(t,s[min(S)] if len(S)==1 else var(fi[S]))
            addto(f,t)
    tot={}
    for j in range(n): addto(tot,var(j))
    G=[tuple(fi[frozenset(pm[v] for v in S)] for S in fam) for pm in PERMS
       if all(frozenset(pm[v] for v in S) in fi for S in fam)]
    return f,s,tot,G
def posdef(M):              # Bareiss: all leading principal minors > 0
    A=[r[:] for r in M]; m=len(A); prev=1
    for k in range(m):
        p=A[k][k]
        if p<=0: return False
        for i in range(k+1,m):
            a=A[i][k]; Ai=A[i]; Ak=A[k]
            for j in range(k+1,m): Ai[j]=(Ai[j]*p-a*Ak[j])//prev
        prev=p
    return True
def readpoly(L):
    p={}
    for e,c in L:
        need(type(e) is str and re.fullmatch(r'[0-5]{10}',e) is not None and type(c) is int and c!=0,'bad monomial')
        k=tuple(int(t) for t in e); need(k not in p,'repeated monomial'); p[k]=c
    need(len(p)>0,'zero polynomial'); return p
# ---------- 2. certificates.  Identity: target = average over G of sum_blocks g * v^T (S/den) v
Q5=[1,-10,85,-410,1045,-1024]                 # q, confirmed below against f on the symmetric line
C0=Fr(4643,10000)
PAIRS=frozenset(S for S in NONS if len(S)==2)
def verify(name,kind):
    with gzip.open(os.path.join(CERT,name+'.json.gz'),'rt') as h: d=json.load(h,parse_float=nofloat,parse_constant=nofloat)
    fam=[frozenset(S) for S in d['family']]
    need(len(fam)==10 and frozenset(fam) in FAMS,name+': not a maximal family')
    need(kind=='flat' or frozenset(fam)==PAIRS,name+': wrong family')
    f,s,tot,G=family(fam); need(len(G)>=1,'group')
    T=addto({},f)
    if kind=='mid':
        line=[0]*6                            # f(p,...,p)
        for e,c in f.items(): line[sum(e)]+=c
        need(line==Q5,'q is not the restriction of f to the symmetric line')
        p={Z:1}
        for k,c in enumerate(Q5): addto(T,p,Fr(-c,10**k)); p=mul(p,tot)   # subtract q(m), m=tot/10
    else: addto(T,{Z:C0},-1)
    need(all(act(T,ep)==T for ep in G),name+': target not invariant')
    gens=[{Z:1}]+[var(j) for j in range(n)]+s
    ext={'flat':[],'low':[(17,-10)],'high':[(-43,20)],'mid':[(-17,10),(43,-20)]}[kind]  # a+b*sum x
    ext=[addto({Z:a},tot,b) for a,b in ext]
    for g in ext: need(all(act(g,ep)==g for ep in G),'extra generator not invariant')
    gens+=ext
    need(len(d['blocks'])>0,'no blocks')
    D=1
    for b in d['blocks']:
        need(integer(b['den'])>0,'den'); D=lcm(D,int(b['den']))
    tot_=[]; bygen=[]; span=[]
    for b in d['blocks']:
        g=readpoly(b['gen']); need(g in gens,name+': generator not allowed')
        v=[readpoly(p) for p in b['basis']]; m=len(v)
        S=[[integer(t) for t in r] for r in b['S']]
        need(m>0 and len(S)==m and all(len(r)==m for r in S),'shape')
        need(all(S[i][j]==S[j][i] for i in range(m) for j in range(i)),'not symmetric')
        need(posdef(S),name+': block not positive definite')
        if g=={Z:1}: span+=v
        w=D//int(b['den']); sq={}
        for i in range(m):
            u={}
            for j in range(m): addto(u,v[j],S[i][j]*w)
            addto(sq,mul(v[i],u))
        for h in bygen:
            if h[0]==g: addto(h[1],sq); break
        else: bygen.append((g,sq))
    P={}
    for g,sq in bygen: addto(P,mul(g,sq))
    # average over G equals T  <=>  (T invariant and) equal coefficient sums on each monomial orbit
    key={}
    def orb(e):
        if e not in key:
            O={next(iter(act({e:1},ep))) for ep in G}; r=min(O)
            for o in O: key[o]=r
        return key[e]
    R={}
    for e,c in P.items(): R[orb(e)]=R.get(orb(e),0)+c
    for e,c in T.items(): R[orb(e)]=R.get(orb(e),0)-c*D
    need(not any(R.values()),name+': identity fails')
    if kind=='mid':       # zero set: every x_j - m is in the span of the G-translates of the sigma_0 basis
        red={}
        def reduce(p):
            p={k:Fr(c) for k,c in p.items()}
            while p:
                k=max(p)
                if k not in red: return p
                addto(p,red[k],-p[k])
            return p
        for v in span:
            for ep in G:
                r=reduce(act(v,ep))
                if r: k=max(r); c=r[k]; red[k]={a:b/c for a,b in r.items()}
        for j in range(n): need(not reduce(addto(dict(tot),var(j),-10)),'uniqueness span')
    print('%-7s %s: |G|=%d, %d blocks, identity and PD OK  %.1fs'%(name,kind,len(G),len(d['blocks']),time.time()-T0),flush=True)
    return frozenset(fam)
pairs=[verify('F0low','low'),verify('F0mid','mid'),verify('F0high','high')]
done=[pairs[0]]+[verify('F%d'%i,'flat') for i in range(1,6)]
cov={frozenset(frozenset(pm[v] for v in S) for S in F) for F in done for pm in PERMS}
need(all(F in cov for F in FAMS),'a maximal family is not covered')
# ---------- 3. one-variable part
ev=lambda c,x: sum(a*Fr(x)**k for k,a in enumerate(c))
dq=[k*c for k,c in enumerate(Q5)][1:]; r=[1,-17,123,-418,512]
need(dq==[-10*c for c in r],"q' = -10 r")
def trim(a):
    a=list(a)
    while a and a[-1]==0: a.pop()
    return a
def rem(a,b):
    a=trim([Fr(t) for t in a]); b=trim([Fr(t) for t in b])
    while len(a)>=len(b):
        c=a[-1]/b[-1]; k=len(a)-len(b)
        for i,t in enumerate(b): a[i+k]-=c*t
        a=trim(a[:-1])
    return a
def sturm(c,a,b):          # number of distinct roots in (a,b], c(a),c(b) nonzero
    need(ev(c,a)!=0 and ev(c,b)!=0,'sturm ends'); ch=[c,trim([k*t for k,t in enumerate(c)][1:])]
    while True:
        t=rem(ch[-2],ch[-1])
        if not t: break
        ch.append([-u for u in t])
    def var_(x):
        s=[ev(p,x) for p in ch]; s=[t for t in s if t]; return sum((x<0)!=(y<0) for x,y in zip(s,s[1:]))
    return var_(a)-var_(b)
need(sturm(r,Fr(0),Fr(1,4))==1 and ev(r,0)>0 and ev(r,Fr(1,4))<0,'r has one sign change on [0,1/4]')
# so q decreases on [0,p*], increases on [p*,1/4]: c* = q(p*) = min q.
lo,hi=Fr(0),Fr(1,4)
for _ in range(60):
    mid=(lo+hi)/2
    if ev(r,mid)>0: lo=mid
    else: hi=mid
need(ev(r,lo)>0 and ev(r,hi)<0 and Fr(17,100)<lo and hi<Fr(43,200),'p* inside the middle range')
cup=min(ev(Q5,lo),ev(Q5,hi)); clo=cup-sum(abs(t) for t in dq)*(hi-lo)   # |q'| <= sum|coeff| on [0,1]
need(cup<C0,'c* < 0.4643')
A=[4300634348,-34562958230,103987291077,-138509828368,68719476736]
comp=[]                    # A(q(p)) mod r(p), Horner
for a in reversed(A):
    t=[Fr(0)]*(len(comp)+len(Q5))
    for i,x in enumerate(comp):
        for j,y in enumerate(Q5): t[i+j]+=x*y
    t[0]+=a; comp=rem(t,r)
need(not comp,'A(c*) = 0')
a0,a1=Fr(464246,10**6),Fr(464247,10**6)
need(a0<clo and cup<a1 and sturm(A,a0,a1)==1,'c* isolated')
def dec(x,k): return '0.'+str(x.numerator*10**k//x.denominator).zfill(k)
print('p* = %s..., c* = %s...'%(dec(lo,15),dec(clo,14)))
print('c* is the only root in (0.464246,0.464247) of 68719476736c^4-138509828368c^3+103987291077c^2-34562958230c+4300634348')
print('ALL OK: Omega_S = c* exactly (unique minimiser: all pairs p*, singletons 1-4p*, no triples).  %.1fs'%(time.time()-T0))
