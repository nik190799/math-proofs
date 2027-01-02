# P = {0,...,5}. Second program for vertical.cpp, with exact fractions. Coordinates X=x-5/2, W=|p-(5/2,0)|^2, a in {-5/2,...,5/2}: |p-a|^2=W-2aX+a^2.
# Method: list all solutions for TWO points by triple-driven branching, check that X_p,X_q,W_q-W_p are determined
# (one free parameter), so a set of such points is a set of (X,dW) relative to its lowest point; then an exact search for the largest set, without using that at most three points have the same x.
from fractions import Fraction as F
from itertools import combinations
import sys
A=[F(2*i-5,2) for i in range(6)]
NAP=[t for t in combinations(range(6),3) if t[0]+t[2]!=2*t[1]]
# unknowns Xp, Xq, D=Wq-Wp. |p-a_i|=|q-a_j| : -2a_i Xp + 2 a_j Xq - D = a_j^2-a_i^2
def eqn(i,j): return [-2*A[i],2*A[j],F(-1),A[j]**2-A[i]**2]
def add(S,v):
    v=v[:]
    for pc,r in S:
        if v[pc]: f=v[pc]; v=[a-f*b for a,b in zip(v,r)]
    for c in range(3):
        if v[c]:
            f=v[c]; v=[a/f for a in v]
            T=[(pc,[a-r[c]*b for a,b in zip(r,v)]) for pc,r in S]+[(c,v)]
            return tuple(sorted((p,tuple(r)) for p,r in T)),1
    return S,(0 if v[3]==0 else -1)
def lin(S): return [(p,list(r)) for p,r in S]
res=set(); und=0
def rec(S,ti,mp,mq):
    global und
    while ti<14:
        T=NAP[ti]
        if any(i+j in(mp,mq) and i<j for i in T for j in T): ti+=1; continue
        c=[]; ok=False
        for i in T:
            for j in T:
                s=add(lin(S),eqn(i,j))
                if s[1]==0: ok=True
                elif s[1]==1: c.append(s[0])
        if ok: ti+=1; continue
        for s in c: rec(s,ti+1,mp,mq)
        return
    if len(S)<3: res.add((mp,mq,S)); return
    v={p:r[3] for p,r in S}; res.add((mp,mq,(v[0],v[1],v[2])))
for mp in range(10):
    for mq in range(10):
        S=()
        if mp: S=add(lin(S),[F(1),F(0),F(0),F(mp-5,2)])[0]
        if mq: S=add(lin(S),[F(0),F(1),F(0),F(mq-5,2)])[0]
        rec(tuple(S),0,mp,mq)
E=set()
for mp,mq,s in res:
    if not isinstance(s[0],F):
        if s!=((0,(F(1),F(-1),F(0),F(0))),(2,(F(0),F(0),F(1),F(0)))): und+=1      # this one is p=q
        continue
    if s[0]==s[1] and s[2]==0: continue
    E.add(s)
xs=[x for s in E for x in s[:2]]
print("solutions for two points",len(res),"undetermined",und,"distinct ordered (Xp,Xq,dW)",len(E),"x range",float(min(xs)+F(5,2)),float(max(xs)+F(5,2)))
best=[0,None]; cnt={}
def go(R,C):
    if len(R)>best[0]: best[0]=len(R); best[1]=R
    cnt[len(R)]=cnt.get(len(R),0)+1
    for k,q in enumerate(C):
        go(R+[q],[u for u in C[k+1:] if (q[0],u[0],u[1]-q[1]) in E])
for x in sorted(set(s[0] for s in E)): go([(x,F(0))],sorted((s[1],s[2]) for s in E if s[0]==x and s[2]>=0))
print("largest set",best[0],", numbers of sets found by size",cnt)
if und or best[0]!=5 or not E or min(xs)!=-5 or max(xs)!=5: sys.exit("NOT CLOSED")
print("CLOSED: at most 5 such pairs, all x in [-2.5,7.5]")
