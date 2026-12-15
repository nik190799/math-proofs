import sys; sys.path.insert(0,'.'); from prof import T_of
from math import gcd
bad=0; att=0
for r in range(2,401):
    T=T_of(r); R=r+2
    for p in range(1,r+1):
        for q in range(p+1,r+1):
            if gcd(p,q)!=1 or p+q>R-1: continue
            s=p+q; c=(p-1)*(q-1); beta=R-s; kappa=max(0,r-(p+2*q-1))  # g=1, beta max: worst
            F=(s-1)*beta+kappa+c+r-1
            if F>T-1: bad+=1
            if F==T-1: att+=1
print("r=2..400 worst case (g=1, beta=R-s): violations",bad,"equality cases",att)
