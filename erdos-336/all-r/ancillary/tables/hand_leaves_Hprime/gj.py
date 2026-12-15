# Lemma GJ check from definitions.
# p<q coprime, s=p+q, beta>=1, beta+s<=R=r+2, A={a,a+p}, B={a',a'+q}, a,a'<=beta, C={1,1+g}, 1<=g<=p+2q-1,
# c=(p-1)(q-1), kappa=max(0,ceil((r-p-2q+1)/g)).  Claim: (q-1)A+pB+kappa C has an r-run with top <= F=(s-1)beta+kappa+c+r-1 <= T-1.
# a=a'=beta is the worst translate (the set is translated by (q-1)a+pa' <= (s-1)beta).
import sys; sys.path.insert(0,'.'); from prof import *
from math import gcd
R0,R1=int(sys.argv[1]),int(sys.argv[2])
for r in range(R0,R1+1):
    T=T_of(r); R=r+2; nt=0; bad=0; worstF=-10**9; seedbad=0
    for p in range(1,r+1):
        for q in range(p+1,r+1):
            if gcd(p,q)!=1: continue
            s=p+q; c=(p-1)*(q-1)
            # seed claim: X={ip+jq: 0<=i<=q-1, 0<=j<=p} contains [c, M-c]
            M=(q-1)*p+p*q; X=sumset([(0,p)]*(q-1)+[(0,q)]*p)
            if not all((X>>x)&1 for x in range(c,M-c+1)): seedbad+=1
            for beta in range(1,R-s+1):
                for g in range(1,p+2*q):
                    L=p+2*q-1
                    kappa=max(0,-(-(r-L)//g))
                    F=(s-1)*beta+kappa+c+r-1
                    worstF=max(worstF,F-(T-1))
                    if F>T-1: bad+=1; print("F>T-1",r,p,q,beta,g,F,T-1)
                    if r<=int(sys.argv[3]):
                        gens=[(beta,p)]*(q-1)+[(beta,q)]*p+[(1,g)]*kappa
                        t=least_run_top(sumset(gens),r); nt+=1
                        if t is None or t>F: bad+=1; print("RUN",r,p,q,beta,g,t,F)
                    if L>=r: break  # kappa=0 for every g: same F
    print(r,"bitset tests",nt,"bad",bad,"seedbad",seedbad,"max F-(T-1)",worstF,flush=True)
