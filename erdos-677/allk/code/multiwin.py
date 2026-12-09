# Exact test of the many-windows lemma (no primality): I_i=(n/i,(n+k)/i], J_j=(m/j,(m+k)/j].
# Hyp: m >= n+k.  Let J = max integer with 2k*J^2 <= m.  Claim: there is at most one reduced fraction a/b with b<=J
# in W=(n/(m+k),(n+k)/m), b>=2 if it exists, and for every j<=J not divisible by b (all j<=J if none) the window J_j
# meets no I_i at all.
from fractions import Fraction as F
from math import isqrt
import random
def check(n,k,m):
    J=isqrt(m//(2*k))
    while 2*k*(J+1)**2<=m: J+=1
    while J>0 and 2*k*J*J>m: J-=1
    lo,hi=F(n,m+k),F(n+k,m)
    fr=set()
    for b in range(1,J+1):
        a=int(lo*b)
        for aa in (a,a+1,a+2):
            if lo<F(aa,b)<hi: fr.add(F(aa,b))
    if len(fr)>1: return False,'two fractions'
    b0=next(iter(fr)).denominator if fr else None
    if b0==1: return False,'b=1'
    for j in range(1,J+1):
        if b0 and j%b0==0: continue
        jl,jh=F(m,j),F(m+k,j)
        # any i with (n/i,(n+k)/i] meeting (jl,jh]?
        i0=max(1,int(F(n)/jh)-1)
        for i in range(i0,i0+4+int((F(n+k)/jl-F(n)/jh))+2):
            if i>=1 and max(F(n,i),jl)<min(F(n+k,i),jh): return False,('meet',j,i)
    return True,J
random.seed(11);bad=0;tot=0;Js=0
for _ in range(60000):
    k=random.randint(2,400); n=random.randint(1,10**random.randint(2,8)); m=random.randint(n+k,3*(n+k))
    ok,info=check(n,k,m); tot+=1
    if not ok: bad+=1; print('FAIL',n,k,m,info)
    else: Js+=info
for k in range(2,12):
    for n in range(1,150):
        for m in range(n+k,3*(n+k)):
            ok,info=check(n,k,m); tot+=1
            if not ok: bad+=1; print('FAIL',n,k,m,info)
print('configs',tot,'failures',bad,'avg J (random part)',Js/60000)
