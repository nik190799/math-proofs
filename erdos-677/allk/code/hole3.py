# Exact test of the two-way window lemma (no primality involved):
# I_a=(n/a,(n+k)/a], J_b=(m/b,(m+k)/b].  Hypotheses: n>=5k, m>=n+k, m+k<2.826(n+k).
# Claim: if J_2 misses I_1 then J_2 misses every I_a (so J_2, length k/2, is prime-free in a collision);
#        otherwise J_3 misses every I_a (so J_3, length k/3, is prime-free), and J_3 lies in [(n+k)/2, n].
from fractions import Fraction as F
import random
def meets(lo1,hi1,lo2,hi2): return max(lo1,lo2)<min(hi1,hi2)   # half-open (lo,hi]
def check(n,k,m):
    I=lambda a:(F(n,a),F(n+k,a)); J=lambda b:(F(m,b),F(m+k,b))
    A=range(1,(n+k)//1+1)
    if not meets(*J(2),*I(1)):
        lo,hi=J(2); return all(not meets(lo,hi,*I(a)) for a in range(1,8))
    lo,hi=J(3)
    return all(not meets(lo,hi,*I(a)) for a in range(1,8)) and lo>=F(n+k,2) and hi<=n
bad=0;tot=0
for k in range(2,40):
    for n in range(5*k,5*k+60):
        for m in range(n+k,int(2.826*(n+k))-k+2):
            if 1000*(m+k)<2826*(n+k):
                tot+=1
                if not check(n,k,m): bad+=1; print('FAIL',n,k,m)
random.seed(3)
for _ in range(200000):
    k=random.randint(2,5000); n=random.randint(5*k,10**random.randint(2,9)+5*k); m=random.randint(n+k,max(n+k,int(2.826*(n+k))-k))
    if 1000*(m+k)<2826*(n+k):
        tot+=1
        if not check(n,k,m): bad+=1; print('FAIL',n,k,m)
print('configs',tot,'failures',bad)
