# GF1: gcd(p,q)=1, p!=q, beta>=1, beta+p<=r+1, q<=r, beta+p+q<=r+2  =>  {1,1+q}, {beta,beta+p} have an r-run, top<=T-1.
# Check: ladder A witness top formula (bitset-verified) ; if > T-1, exact search over multiplicities.
import sys; sys.path.insert(0,'.'); from prof import *
from math import gcd
R0,R1=int(sys.argv[1]),int(sys.argv[2])
for r in range(R0,R1+1):
    T=T_of(r); nA=0; nexact=0; fail=0; worstA=-10**9; handfail=0
    for q in range(1,r+1):
        for p in range(1,r+1):
            if p==q or gcd(p,q)!=1: continue
            for beta in range(1,r+2):
                if beta+p>r+1 or beta+p+q>r+2: continue
                if q==1:
                    top=2*r-2 if True else 0  # b_1=1 run [r-1,2r-2]
                    S=sumset([(1,1)]*(r-1)); t=least_run_top(S,r)
                    if t>T-1: fail+=1
                    continue
                m=-(-((q-1)*p+r-1)//q)
                topA=m+(q-1)*(beta+p)+r-1
                if r<=40:
                    S=sumset([(1,q)]*m+[(beta,p)]*(q-1)); t=least_run_top(S,r)
                    assert t is not None and t<=topA, (r,p,q,beta,t,topA)
                # hand bound claim: topA <= (r+1)^2/4+5r/2-3/2
                if 4*topA > (r+1)**2+10*r-6: handfail+=1; print("handbound fails",r,p,q,beta,topA)
                worstA=max(worstA,topA-(T-1))
                if topA<=T-1: nA+=1; continue
                # exact search
                best=None
                for a in range(0,3*r):
                    for k in range(0,3*r):
                        if a+k==0 or a+k*beta+r-1>T-1: continue
                        t=least_run_top(sumset([(1,q)]*a+[(beta,p)]*k),r)
                        if t is not None and t<=T-1: best=t; break
                    if best is not None: break
                if best is None: fail+=1; print("FAIL",r,p,q,beta)
                else: nexact+=1
    print(r,"ladderA ok",nA,"needed exact",nexact,"fail",fail,"handboundfail",handfail,"max topA-(T-1)",worstA,flush=True)
