# Ladder: U_n + V_n sqrt3 = (1+sqrt3)(2+sqrt3)^n, n in Z. Need 4U+5 and 4V+5 both squares.
# Sieve: for modulus L, find residues n mod L that survive mod-p square tests for primes p whose period divides L.
from math import gcd
def step(u,v,m): return ((2*u+3*v)%m,(u+2*v)%m)
def period(p):
    u,v=1%p,1%p; s=(u,v); n=0
    while True:
        u,v=step(u,v,p); n+=1
        if (u,v)==s: return n
def ok_mod(p,L):
    # residues r mod L allowed by prime p (needs period | L)
    T=period(p); sq={x*x%p for x in range(p)}
    u,v=1,1; good=[]
    for n in range(T):
        good.append(((4*u+5)%p in sq) and ((4*v+5)%p in sq)); u,v=step(u,v,p)
    return [good[r%T] for r in range(L)]
P=[p for p in range(3,3000) if all(p%q for q in range(2,int(p**.5)+1))]
per={p:period(p) for p in P}
for L in [2**6*3*5, 2**7*3*5*7, 2**8*3**2*5*7]:
    alive=[True]*L; used=[]
    for p in P:
        if L%per[p]==0:
            a=ok_mod(p,L); alive=[x and y for x,y in zip(alive,a)]; used.append(p)
    surv=[r for r in range(L) if alive[r]]
    print('L=',L,'primes used',len(used),'survivors',surv[:20],'count',len(surv))
