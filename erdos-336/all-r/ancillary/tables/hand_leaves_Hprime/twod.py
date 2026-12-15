# Theorem 2D check from definitions: all profiles with |D|<=2, r = 2..R.
import sys; sys.path.insert(0,'.'); from prof import *
from math import gcd
R=int(sys.argv[1])
def mintop2(r,gens,cap):
    best=None
    # gens list of (b,d); up to 2 generators; enumerate multiplicities
    if len(gens)==1:
        (b1,d1)=gens[0]
        for m in range(1,cap):
            if m*b1+r-1>cap: break
            t=least_run_top(sumset([(b1,d1)]*m),r)
            if t is not None and (best is None or t<best): best=t
        return best
    (b1,d1),(b2,d2)=gens
    for m in range(0,cap):
        if m*b1+r-1>cap: break
        S1=sumset([(b1,d1)]*m)
        for k in range(0,cap):
            if m+k==0: continue
            if m*b1+k*b2+r-1>cap: break
            t=least_run_top(S1 if k==0 else (lambda S: S)(sumset([(b1,d1)]*m+[(b2,d2)]*k)),r)
            if t is not None and (best is None or t<best): best=t
    return best
for r in range(2,R+1):
    T=T_of(r); nconn=0; worst=-10**9; structfail=0; mintopfail=0
    # |D|=1
    for d in range(1,r+1):
        for bd in range(1,r+2-d):
            if connected(r,{d:bd}):
                nconn+=1
                if not (d==1 and bd==1): structfail+=1; print("1diff conn",r,d,bd)
    for p in range(1,r+1):
        for q in range(p+1,r+1):
            for bp in range(1,r+2-p):
                for bq in range(1,r+2-q):
                    b={p:bp,q:bq}
                    if not connected(r,b): continue
                    nconn+=1
                    # structure claim
                    ok = (b.get(1)==1) or ({p,q}=={1,2})
                    if not ok:
                        if gcd(p,q)!=1: ok=False
                        else:
                            if bq==1: ok = bp+p+q<=r+2
                            if not ok and bp==1: ok = bq+p+q<=r+2
                    if not ok: structfail+=1; print("STRUCT",r,b)
                    if r<=int(sys.argv[2]):
                        mt=mintop2(r,[(bp,p),(bq,q)],T+5)
                        if mt is None or mt>T-1: mintopfail+=1; print("MINTOP",r,b,mt,T-1)
                        else: worst=max(worst,mt-(T-1))
    print(r,"connected |D|<=2:",nconn,"struct fails",structfail,"mintop fails",mintopfail,"max mintop-(T-1)",worst,flush=True)
