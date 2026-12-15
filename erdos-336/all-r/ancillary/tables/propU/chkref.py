# independent check of refined vectors: every t-branch is infeasible (b<2 below n / b<1), or has a BCP among edge labels
# (+ n with b_n=1), or the printed cover (over edge labels + helpers l_d, l_d+d with b = r+1-h) is valid and <= TGT.
import sys
from math import gcd
def M_of(n,ms):
    best={0:0}
    for v,c in ms:
        for _ in range(c):
            nb=dict(best)
            for p,s in best.items():
                q=(p+v)%n
                if q not in nb or s+v<nb[q]: nb[q]=s+v
            best=nb
    return None if len(best)<n else max(best.values())
lines=[l.split() for l in open(sys.argv[1])]
i=0; nv=0; bad=0; nbr=0
while i<len(lines):
    L=lines[i]; assert L[0]=='RV'; n,m,A=map(int,L[1:4]); r=n+m; TGT=r*(r+4)//3-m
    lens=[tuple(map(int,t.split(':'))) for t in L[4:]]
    E=[(v,l) for v,l in lens if l>0]
    i+=1; br={}
    while i<len(lines) and lines[i][0]=='RB': br[int(lines[i][1])]=lines[i]; i+=1
    nv+=1
    for mask in range(1<<len(E)):
        bots={}; ok=True; helpers=[]
        for e,(v,l) in enumerate(E):
            t=(mask>>e)&1; b=r+1+t-l-v
            if (v<n and b<2) or b<1: ok=False
            bots[v]=b
            if t: helpers+= [l, l+v]
        if not ok:
            if mask in br: print("extra branch",n,m,A,mask)
            continue
        nbr+=1
        bcp=any(gcd(v,n)==1 and max(b,1)+v+n<=r+2 for v,b in bots.items()) or \
            any(gcd(v,w)==1 and max(bots[v],bots[w])+v+w<=r+2 for v in bots for w in bots if v<w)
        if mask not in br: bad+=1; print("missing branch",n,m,A,mask); continue
        rec=br[mask]
        if rec[2]=='BCP':
            if not bcp: bad+=1; print("false BCP",n,m,A,mask)
            continue
        allb=dict(bots)
        for h in helpers:
            if h==n or h<1 or h>r or h in allb: continue
            allb[h]=max(r+1-h, 2 if h<n else 1)
        k=rec.index('|'); x=list(map(int,rec[k+1:])); d1,c1,d2,c2,d3,c3,claim=x
        ms=[(d,c) for d,c in ((d1,c1),(d2,c2),(d3,c3)) if c>0]
        if any(d not in allb for d,c in ms): bad+=1; print("label not available",n,m,A,mask,ms); continue
        M=M_of(n,ms)
        if M is None: bad+=1; print("no coverage",n,m,A,mask); continue
        cost=sum(c*allb[d] for d,c in ms)+M+-(-(M+r)//n)
        if cost>TGT or cost!=claim: bad+=1; print("cost",n,m,A,mask,cost,claim,TGT)
print("refined vectors",nv,"feasible branches",nbr,"bad",bad)
