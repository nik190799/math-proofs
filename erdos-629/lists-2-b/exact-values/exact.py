# Integer-only upper bounds for powers of 2, and the exact tests used by the checker. No floating point in this file.
from math import isqrt
P=96; ONE=1<<P; Q=1<<20            # exponents are integers e meaning e/Q ; values are integers v meaning v/2^P
def _csqrt(n):
    s=isqrt(n); return s if s*s==n else s+1
def _mul(a,b): return -((-a*b)>>P)   # ceiling product
_r=[2*ONE]
for _ in range(20): _r.append(_csqrt(_r[-1]<<P))   # _r[k] >= 2^(2^-k)
def _tab(kset):                      # table of products over bit subsets
    t=[ONE]
    for k in kset: t=t+[_mul(x,_r[k]) for x in t]
    return t
_LO=_tab([20,19,18,17,16,15,14,13,12,11]); _HI=_tab([10,9,8,7,6,5,4,3,2,1])
def up(e):                           # integer >= 2^P * 2^(e/Q)
    n=e>>20; f=e&(Q-1); v=_mul(_LO[f&1023],_HI[f>>10])
    return v<<n if n>=0 else -((-v)>>(-n))
# all weights are integers in units of 1/1024, so products are in units 1/Q
def w1(D,r,b,M,N,a,t):               # Theorem 4, weight a everywhere, t at v:  True => impossible
    base=a*a*(M-D)+a*t*D-2048*a*b
    return (N-r)*up(base)+r*up(base+2048*(a-t))<ONE
def w2(ta,tu,x,b,M,N,a,z1,z2):       # adjacent u,v (types ta,tu), x common members, weights a+z1,a+z2 there
    if a+z1<0 or a+z2<0 or a<0: return False
    base=a*a*M-2048*a*b+a*(z1*ta[0]+z2*tu[0])+z1*z2
    return ((N-ta[1]-tu[1]+x)*up(base)+(ta[1]-x)*up(base-2048*z1)+(tu[1]-x)*up(base-2048*z2)+x*up(base-2048*(z1+z2)))<ONE
def w3(tr,rng,b,M,N,a,lam,mu):       # triangle. lam: list of (z1,z2,z3,l) ints l>=0. mu: 7 ints m1,m2,m3,(12),(13),(23) in units 2^-40; returns True => impossible
    # sum_z l*Lemma2(z):  sum_pat n_pat*U_pat >= L*ONE  for every real pattern count vector n>=0 ; bound the left side by linear duality
    if a<0: return False
    L=0; U=[0]*8
    for z1,z2,z3,l in lam:
        if l<0 or a+min(z1,z2,z3)<0: return False
        L+=l; base=a*a*M-2048*a*b+a*(z1*tr[0][0]+z2*tr[1][0]+z3*tr[2][0])+z1*z2+z1*z3+z2*z3
        for p in range(8): U[p]+=l*up(base-2048*(z1*(p&1)+z2*(p>>1&1)+z3*(p>>2&1)))
    sh=lambda m:m<<(P-40)
    m0=None
    for p in range(8):
        q=[p&1,p>>1&1,p>>2&1]
        v=U[p]-sh(sum(mu[i]*q[i] for i in range(3))+mu[3]*q[0]*q[1]+mu[4]*q[0]*q[2]+mu[5]*q[1]*q[2])
        if m0 is None or v>m0: m0=v
    tot=N*m0+sh(sum(mu[i]*tr[i][1] for i in range(3)))
    for k in range(3):
        lo,hi=rng[k]; tot+=sh(max(mu[3+k]*lo,mu[3+k]*hi))
    return tot<L*ONE
def wB(D,r,Mp,rho,b,N,c):            # residual jam after painting v blue (uniform weight c) : True => impossible
    base=c*c*Mp-2048*c*b
    # 2^base*[(N-r)+(4^{cD}-1)*rho/D] < 1
    return D*(N-r)*up(base)+rho*(up(base+2048*c*D)-0)-rho*lowexp(base)<D*ONE
def lowexp(e):                       # integer <= 2^P*2^(e/Q), from 1/2^(-x)
    return (ONE*ONE)//up(-e)
from functools import lru_cache
@lru_cache(None)
def m3(a1,a2,a3):                    # least edges of a jam with 3 members of sizes a1,a2,a3 (lower bound, Lemma 6)
    best=10**9
    for y1 in range(min(a2,a3)+1):
        for y2 in range(min(a1,a3-y1)+1):
            for y3 in range(min(a1-y2,a2-y1)+1):
                x1=a1-y2-y3; x2=a2-y1-y3; x3=a3-y1-y2
                best=min(best,y1*y2+y1*y3+y2*y3+x1*y1+x2*y2+x3*y3+min(x1*x2,x1*x3,x2*x3))
    return best
@lru_cache(None)
def small(Np,b,D,rho):               # least edges of the residual jam, Np in 1,2,3 members, sizes b-k_S, 0<=k_S<=min(D,b), sum k_S<=rho ; None = impossible
    K=min(D,b)
    if Np==1: return 0 if K>=b and rho>=b else None
    if Np==2: return min((b-i)*(b-min(K,rho-i)) for i in range(min(K,rho)+1))
    return min(m3(*sorted((b-i,b-j,b-min(K,rho-i-j)))) for i in range(min(K,rho)+1) for j in range(min(i,rho-i)+1))
PR4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def w4(q,rng,b,M,N,a,lam,mu):        # K4 with types q; same scheme as w3 with 16 patterns. lam: (z1..z4,l); mu: 4 vertex + 6 pair multipliers
    if a<0: return False
    L=0; U=[0]*16
    for *z,l in lam:
        if l<0 or a+min(z)<0: return False
        L+=l; base=a*a*M-2048*a*b+a*sum(z[i]*q[i][0] for i in range(4))+sum(z[i]*z[j] for i,j in PR4)
        for p in range(16): U[p]+=l*up(base-2048*sum(z[i] for i in range(4) if p>>i&1))
    sh=lambda m:m<<(P-40)
    m0=max(U[p]-sh(sum(mu[i] for i in range(4) if p>>i&1)+sum(mu[4+k] for k,(i,j) in enumerate(PR4) if p>>i&1 and p>>j&1)) for p in range(16))
    tot=N*m0+sh(sum(mu[i]*q[i][1] for i in range(4))+sum(max(mu[4+k]*rng[k][0],mu[4+k]*rng[k][1]) for k in range(6)))
    return tot<L*ONE
