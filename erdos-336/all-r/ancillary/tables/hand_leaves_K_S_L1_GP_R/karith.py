# Theorem K arithmetic, written from the statements only.
import math, sys
from math import gcd, ceil
def T(r): return r*(r+4)//3
def gam(e):
    if e<=0: return 0
    return [0,2,4,6,9,14,17][e] if e<=6 else (e+3)**2//4-1
# (1) GL case table re-derived: worst over k of the case bounds, given r >= l+e with l >= max(1,e-1), l>=4 if e>=3, l>=2 if e==2
def V2(x,r):  # cost bound to finish from deficit x under V2 hypothesis
    return max(x+1,2*x-1) if r>=3*x-2 else 2*x+1
def glcase(e,r):
    worst=0
    # k<=2 (A)
    worst=max(worst,2*e)
    # k>=e+2 (B)
    worst=max(worst,e+1)
    # k=e+1 (C)
    worst=max(worst,V2(e,r))
    for k in range(3,e+1):  # (D) refined
        worst=max(worst, k*(e-k+1)+max(k-1,V2(k-1,r)))
    return worst
bad=[]
for e in range(1,200):
    lmin=max(1,e-1)
    if e==2: lmin=max(lmin,2)
    if e>=3: lmin=max(lmin,4)
    w=max(glcase(e,lmin+e+t) for t in range(0,3))
    w=glcase(e,lmin+e)  # smallest r is the worst (V2 monotone in r)
    if w>gam(e): bad.append((e,w,gam(e)))
print("GL case table vs gamma, e=1..199, minimal r:", "OK" if not bad else bad[:10])
print("  e=2 with l=1 (r=3):", glcase(2,3), "vs gamma 4  -> needs l>=2")
# (2) sigma >= ceil(E+E^2/3) and gamma(E)<=that, worst beta=R-s, all r<=600
viol=0; att=0
for r in range(6,601):
    R=r+2
    for q in range(2,r+1):
        for p in range(1,q):
            s=p+q
            if gcd(p,q)!=1 or s>R-1: continue
            beta=R-s
            F0=(s-1)*beta+(p-1)*(q-1)+r-1
            sig=T(r)-1-F0; E=R-1-s-q
            need=max(0,ceil(E+E*E/3)) if E>=1 else 0
            if sig<need: viol+=1
            if E>=1 and sig==need: att+=1
print("sigma>=ceil(E+E^2/3) (and >=0 for E<=0), r=6..600:", "violations",viol,"; equality cases",att)
print("gamma(E)<=ceil(E+E^2/3), E=1..5000:", all(gam(E)<=ceil(E+E*E/3) for E in range(1,5001)))
# (3) Regime 2 exact: worst beta, best j with GL hypotheses
def regime2(rmax):
    fails=[]
    for r in range(6,rmax+1):
        R=r+2
        for q in range(2,r+1):
            for p in range(1,q):
                s=p+q
                if gcd(p,q)!=1 or s>R-1: continue
                L=p+2*q-1; E=r-L
                if E<=L+1: continue   # regime 1
                beta=R-s; F0=(s-1)*beta+(p-1)*(q-1)+r-1; sig=T(r)-1-F0
                best=None
                for j in range(0,r):
                    l=L+j*q; e=r-l
                    if e<=0: c=j*beta
                    elif e<=l+1 and l>=4: c=j*beta+gam(e)
                    else: continue
                    best=c if best is None else min(best,c)
                    if e<=0: break
                if best is None or best>sig: fails.append((r,p,q,best,sig))
    return fails
f=regime2(int(sys.argv[1]) if len(sys.argv)>1 else 400)
print("Regime 2 exact (worst beta, best j), r=6..%s: fails"%(sys.argv[1] if len(sys.argv)>1 else 400), len(f), f[:5])
