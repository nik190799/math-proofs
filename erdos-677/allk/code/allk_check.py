# Finite checks behind the all-k theorem (see allk-theorem.md).
import math, random
from sympy import primerange, isprime
# (i) last consecutive primes p<p' with p' > 17p/16, up to 2.1e6 (beyond: Schoenfeld 1976, prime in (x, x+x/16597], x>=2010760)
ps=list(primerange(2,2_100_000)); last=max(p for p,q in zip(ps,ps[1:]) if 16*q>17*p)
x0=ps[ps.index(last)+1]; print("last p with next prime > 17p/16:",last,"-> for x >=",last+1,"... use x0 =",x0)
# (ii) brute force: no collision with m < x0 (all k, n with n+k <= m < x0)
L=lambda n,k: math.lcm(*range(n+1,n+k+1)); c=0
for k in range(2,x0):
    seen={}
    for n in range(0,x0):
        v=L(n,k)
        for n0 in seen.get(v,[]):
            if n>=n0+k: c+=1; print("COLLISION",k,n0,n)
        seen.setdefault(v,[]).append(n)
print("collisions with m <",x0,":",c)
# (iii) hole lemma test on the weaker hypothesis actually used:
#   n >= 5k, n+k <= m, m+k < 2.826(n+k), every prime in (n,n+k] has a multiple in (m,m+k]
#   => (n,n+k] has a prime-free real interval of length >= k/4.
random.seed(5); tested=0; bad=0
def hole(n,k):
    pts=[n]+[p for p in range(n+1,n+k+1) if isprime(p)]+[n+k+1e-9]   # (x,x+h] prime-free: between consecutive primes, ends at n and n+k
    best=0
    for a,b in zip(pts,pts[1:]): best=max(best,(b-a) if b<=n+k else (n+k-a))
    return best
for k in list(range(2,60))+[97,150,300]:
    for n in range(5*k,5*k+400):
        pr=[p for p in range(n+1,n+k+1) if isprime(p)]
        for m in range(n+k,int(2.826*(n+k))-k+1):
            if all((m+k)//p*p>m for p in pr):
                tested+=1
                if hole(n,k)<k/4: bad+=1; print("HOLE FAIL",k,n,m)
print("hole lemma: configurations satisfying hypothesis:",tested,"failures:",bad)
