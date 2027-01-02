# Lemmas 1 and 2: every five points on a line with a good four and two equal distances occur in a chart, on a half edge or among the special sets. Exact fractions. usage: cover.py CHARTS UNITS
import random,sys,itertools as I
from fractions import Fraction as Q
from math import gcd
from functools import reduce
random.seed(5)
def pat(A):
    return sorted(A)
def dists(A): return [abs(a-b) for a,b in I.combinations(A,2)]
def goodfour(A): return any(len(set(dists(F)))==6 for F in I.combinations(A,4))
def canon(A):
    A=sorted(A); r=[]
    for B in (A,[-x for x in reversed(A)]):
        g=B[-1]-B[0]; r.append(tuple((x-B[0])/g for x in B))
    return min(r)
def load(fn): 
    o=[]
    for l in open(fn):
        q=l.split(); c=list(map(int,q[1:])); o.append((q[0],[c[3*i:3*i+3] for i in range(5)]))
    return o
ch=load(sys.argv[1]);U=load(sys.argv[2]);ed=[x for x in U if x[0][0]!='S'];sp=[x for x in U if x[0][0]=='S']
SP={canon([Q(c[0]) for c in s[1]]) for s in sp}
def lab(A):   # all representations as M(d,e), I(a,b,e) in the cone (labelled order as in cells.py)
    R=[]
    for sg in(1,-1):
        B=[sg*x for x in A]
        for p,q,r in I.permutations(B,3):
            if p<q<r and p+r==2*q:
                d,e=sorted(x-q for x in B if x not in(p,q,r))
                if -d<=e and d<=e: R.append(('M',(p-q,Q(0),r-q,d,e)))
        for F in I.combinations(sorted(B),4):
            if F[0]+F[3]==F[1]+F[2]:
                c=(F[0]+F[3])/2;e=[x for x in B if x not in F][0]-c
                if e>=0:R.append(('I',tuple(x-c for x in F)[0:4]+(e,)))
    return R
def solve3(M,b):  # cramer
    def det(m): return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
    D=det(M)
    if D==0:return None
    return [det([[b[i] if j==k else M[i][j] for j in range(3)] for i in range(3)])/D for k in range(3)]
def inchart(A):
    out=[]
    for fam,P in lab(A):
        idx=(2,3,4)
        for nm,c in ch:
            if nm[0]!=fam: continue
            x=solve3([[Q(v) for v in c[i]] for i in idx],[P[i] for i in idx])
            if x is None: print('singular',nm);continue
            l,ls,lsr=x
            if l>0 and 0<ls<=l and 0<lsr<=ls:
                assert all(c[i][0]*l+c[i][1]*ls+c[i][2]*lsr==P[i] for i in range(5)); out.append(nm)
    return out
def inedge(A):
    out=[]
    S=sorted(A)
    for sg in(1,-1):
        B=sorted(sg*x for x in A)
        for nm,c in ed:
            # order of points in s in (0,1): by value at s=1/2
            z=sorted(c,key=lambda t:(2*t[0]+t[1]))
            a=[t[0]-z[0][0] for t in z];b=[t[1]-z[0][1] for t in z];g=[x-B[0] for x in B]
            # lam*(a+s b)=g
            sol=None
            for i,j in I.combinations(range(1,5),2):
                D=a[i]*b[j]-a[j]*b[i]
                if D: sol=((g[i]*b[j]-g[j]*b[i])/D,(a[i]*g[j]-a[j]*g[i])/D);break
            if sol and sol[0]>0 and 0<sol[1]<=sol[0] and all(sol[0]*a[i]+sol[1]*b[i]==g[i] for i in range(5)): out.append(nm)
    return out
def rk(A): # dimension of the solution space of the equalities pattern: 2 coincidences 'generic' etc.
    d={}
    for a,b in I.combinations(range(5),2): d.setdefault(abs(A[a]-A[b]),[]).append((a,b))
    return d
from collections import Counter
CNT=Counter();HO=Counter();miss=[]
def check(A,tag):
    if len(set(A))<5: return
    ds=dists(A)
    if len(set(ds))==10: return
    gf=goodfour(A)
    k=[]
    if inchart(A): k.append('chart')
    if inedge(A): k.append('edge')
    if canon(A) in SP: k.append('special')
    if not gf:
        HO[canon(A)]+=1;CNT[tag,'nogood','+'.join(k)]+=1
        return
    CNT[tag,'good','+'.join(k)]+=1
    if not k: miss.append(A)
def rq(n=1000): return Q(random.randint(-n,n),random.randint(1,n))
import sys
# 1 random M, I
for _ in range(1500):
    check([Q(-1),Q(0),Q(1),rq(),rq()],'M'); a,b,e=rq(),rq(),rq(); check([-a,a,-b,b,e],'I')
# 2 small integer sets: all 5-subsets of 0..N up to similarity
seen=set()
for N in range(4,15):
    for c in I.combinations(range(1,N),3):
        A=[Q(0)]+[Q(x) for x in c]+[Q(N)]
        k=canon(A)
        if k in seen: continue
        seen.add(k);check(A,'int')
bad=[k for k in HO if not (k[1]+k[3]==1 and k[2]*2==1)]
print('no good four, not symmetric:',[tuple(x*reduce(lambda a,b:a*b//gcd(a,b),[y.denominator for y in k]) for x in k) for k in bad])
# 3 random points on each plane of the arrangement, and at distance 1e-2, 1e-4, 1e-9
F={'M':[(0,0,-1),(0,0,0),(0,0,1),(1,0,0),(0,1,0)],'I':[(0,-1,0),(-1,0,0),(1,0,0),(0,1,0),(0,0,1)]}
for fam,f in F.items():
    d=[tuple(x-y for x,y in zip(a,b)) for a,b in I.combinations(f,2)]
    L={tuple(x+e*y for x,y in zip(a,b)) for a,b in I.combinations(d,2) for e in(1,-1)}|set(d)
    for l in L:
        if not any(l): continue
        for t in range(3):
            i=[j for j in range(3) if l[j]][0];v=[Q(random.randint(-60,60),random.randint(1,40)) for _ in range(3)]
            v[i]=-sum(Q(l[j])*v[j] for j in range(3) if j!=i)/l[i]
            for h in(0,Q(1,100),Q(1,10**4),Q(1,10**9)):
                w=list(v);w[i]+=h
                check([sum(p[j]*w[j] for j in range(3)) for p in f],'plane')
n=Counter()
for k,v in CNT.items(): n[k[1]+' '+k[2]]+=v
print('sets with a good four, by the place where they occur:',dict((k,v) for k,v in n.items() if k[:4]=='good'))
print('COVER: sets with a good four %d, missed %d; sets of integers 0..14 without a good four, not symmetric: %d'%(sum(v for k,v in CNT.items() if k[1]=='good'),len(miss),len(bad)))
