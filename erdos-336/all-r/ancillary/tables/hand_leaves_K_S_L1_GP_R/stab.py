# Theorem S worst-case case table, re-derived from the proof text.
import sys
from math import gcd, ceil
def T(r): return r*(r+4)//3
def cdiv(a,b): return -(-a//b)
def caseN(n,r):
    w=-1
    for g in range(2,n//2+1):
        if n%g==0:
            K=n//g+g-2; w=max(w,K*(r+1)+cdiv((K+1)*r,n))
    return w
def caseU(n,r):
    w=-1
    for c in range(2,n//2+1):
        if gcd(c,n)==1:
            K=c+cdiv(n,c)-2; w=max(w,K*(r+1)+cdiv((K+1)*r,n))
    return w
def caseS1(n,r):
    # n-1 copies of d with l>=n-1: tau<=r+3-n, d<=tau-1
    best=-1
    for tau in range(2,r+4-n):
        for d in range(1,tau):
            if d%n==0: continue
            b=tau-d; M=(n-1)*d
            best=max(best,(n-1)*b+M+cdiv(M+r,n))
    return best
def caseS2(n,r,helper):
    worst=-1; arg=None
    for a in range(1,n):
        if gcd(a,n)!=1: continue
        for lp in range(1,n-1):
            for lm in range(1,n-1):
                if not ((lp>=n-a and lm>=a-1) or (lp>=n-a-1 and lm>=a)): continue
                # worst over representatives and t; then best over i
                def opts(l,res):
                    out=[]
                    for d in range(res,r+1,n):
                        for t in (0,1):
                            b=r+1+t-l-d
                            if b<1: continue
                            if t==1:
                                if b<2: continue
                                h1,h2=l,l+d   # helpers must be in D (<= r) and, in Case S, == 0 or +-a mod n
                                if h2>r: continue
                                if helper and any(h%n not in (0,a%n,(n-a)%n) for h in (h1,h2)): continue
                            out.append((b,d))
                    return out
                P=opts(lp,a); Mn=opts(lm,n-a)
                for (bp,dp) in P:
                    for (bm,dm) in Mn:
                        c=min(i*bp+(n-1-i)*bm+max(i*dp,(n-1-i)*dm)+cdiv(max(i*dp,(n-1-i)*dm)+r,n) for i in range(0,n))
                        if c>worst: worst=c; arg=(a,lp,lm,bp,dp,bm,dm)
    return worst,arg
r0,r1=int(sys.argv[1]),int(sys.argv[2]); helper=(sys.argv[3]=='h')
tot_fail=[]
for r in range(r0,r1+1):
    minslack=10**9
    for n in range(2,(r+3)//2+1):
        tgt=T(r)+n-r
        vals={'N':caseN(n,r),'U':caseU(n,r),'S1':caseS1(n,r)}
        s2,arg=caseS2(n,r,helper); vals['S2']=s2
        for k,v in vals.items():
            if v>tgt: tot_fail.append((r,n,k,v-tgt,arg if k=='S2' else None))
            if v>=0: minslack=min(minslack,tgt-v)
    print(r,"min slack",minslack,flush=True)
print("FAILURES:",tot_fail)
