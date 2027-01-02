# The sets that reach M(k), k = 5..20, in exact arithmetic: points are elements of Z[t], t = exp(2 pi i/24) or exp(2 pi i/2k), written as integer vectors modulo the cyclotomic polynomial.
# For every set all 5-subsets are looked at; each must have two equal distances.
import itertools
from math import gcd
def pmod(p,f):
    p=p[:]
    while len(p)>=len(f):
        c=p[-1]
        for i,a in enumerate(f): p[len(p)-len(f)+i]-=c*a
        p.pop()
    return p
def cyclo(n):   # x^n-1 divided by the cyclotomic polynomials of the proper divisors
    p=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            f=cyclo(d); q=[0]*(len(p)-len(f)+1); r=p[:]
            for i in range(len(q)-1,-1,-1):
                q[i]=r[i+len(f)-1]
                for j,a in enumerate(f): r[i+j]-=q[i]*a
            assert not any(r); p=q
    return p
def d2(P,Q,N,F):   # |P-Q|^2 = z * conjugate(z), P and Q given as {exponent: integer}
    z=dict(P)
    for e,c in Q.items(): z[e]=z.get(e,0)-c
    v=[0]*N
    for e,c in z.items():
        for g,d in z.items(): v[(e-g)%N]+=c*d
    return tuple(pmod(v,F))
def free(S,N):
    F=cyclo(N); n=len(S); D={}; num={}
    for a in range(n):
        for b in range(a):
            q=d2(S[a],S[b],N,F); D[a,b]=D[b,a]=num.setdefault(q,len(num))
    zero=tuple(pmod([0]*N,F)); assert zero not in num       # all points different
    return all(len({D[x] for x in itertools.combinations(c,2)})<10 for c in itertools.combinations(range(n),5))
M={5:21,6:25,7:15,8:17,9:19,10:21,11:12,12:25,**{k:k+1 for k in range(13,21)}}; ok=True
for k in M:
    if k in (6,12): N=12; S=[{}]+[{j:1} for j in range(12)]+[{j:1,(j+1)%12:-1} for j in range(12)]; text="two 12-gons, radii 1 and |1-t|=2 sin 15, turned by 15 degrees, and the centre"
    elif k in (5,10): N=20; S=[{}]+[{2*j:1} for j in range(10)]+[{2*j+1:2} for j in range(10)]; text="two 10-gons, radii 1 and 2, turned by 18 degrees, and the centre"
    elif k in (7,8,9): N=k; S=[{}]+[{j:1} for j in range(k)]+[{j:2} for j in range(k)]; text=f"two {k}-gons, radii 1 and 2, same directions, and the centre"
    else: N=k; S=[{}]+[{j:1} for j in range(k)]; text=f"the {k}-gon and its centre"
    f=free(S,N) and len(S)==M[k]; ok&=f; print(f"k={k}: {len(S)} points, {text}: {'5-free' if f else 'WRONG'}")
t=free([{}]+[{j:1} for j in range(21)],21); print("control, 21-gon and its centre:", "5-free, WRONG" if t else "not 5-free, as it must be"); ok&=not t
print("EXAMPLES","OK" if ok else "FAILED"); raise SystemExit(not ok)
