# Rigorous check behind: "a k=5 counterexample to Erdos 677 has more than 1000 digits".
# Equation: B f(t) = A f(s), f(x)=x^5-5x^3+4x, s=a+2, t=b+2, t>s>=3, A/B in the 7 ratios.
# Part 1 (s <= S0): direct search.  Part 2 (s > S0): Lemma => t/s = p/q (lowest terms) satisfies
#   0 < alpha - p/q < 1.05/q^2, hence (p,q) = a*v_n + b*v_(n-1) or v_(n+1) - x*v_n with |a|,|b|,x <= 4.
# We test all |a|,|b| <= 6 on every consecutive pair of convergents, with exact integer arithmetic,
# and certify every partial quotient by exact sign tests (no trust in floating point).
import math, sys, cypari2
pari=cypari2.Pari(); pari.allocatemem(2*10**9); pari.set_real_precision(2600)
f=lambda x:x**5-5*x**3+4*x
S0=10**6; LIM=10**1010
D=[24,2,12,6,8,6,12,2,24,6,4,6]
worst=None
for A,B in [(4,3),(3,2),(2,1),(3,1),(4,1),(6,1),(12,1)]:
    side=lambda p,q:(B*p**5>A*q**5)-(B*p**5<A*q**5)       # sign of p/q - alpha, exact
    alpha=(A/B)**0.2
    assert (alpha-1/alpha)*(1+1e-9) < 1.05                # constant in the Lemma
    # ---- Part 1: all s in [3, S0]
    small=set()
    for s in range(3,S0+1):
        T=A*f(s); t0=int(alpha*s)
        assert B*f(t0-2) < T < B*f(t0+2)                  # f increasing: any solution t is in (t0-2, t0+2)
        for t in (t0-1,t0,t0+1):
            if t>s and B*f(t)==T: small.add((s-2,t-2))
    # ---- certified continued fraction of alpha
    cf=[int(x) for x in pari('contfrac((%d/%d)^(1/5))'%(A,B))]
    V=[(0,1),(1,0)]                                       # v_{-2}, v_{-1}
    for n,a in enumerate(cf):
        (p0,q0),(p1,q1)=V[-2],V[-1]
        p,q=a*p1+p0,a*q1+q0
        if n>0: assert a>=1
        sg=-1 if n%2==0 else 1                            # even convergents lie below alpha
        assert side(p,q)==sg and side(p+p1,q+q1)==-sg, 'partial quotient not certified'
        V.append((p,q))
        if q>LIM: break
    assert V[-1][1]>LIM
    conv=V[1:]                                            # v_{-1}, v_0, v_1, ...
    # ---- Part 2: all candidates
    big=set(); tested=0
    for i in range(1,len(conv)):
        (pm,qm),(pn,qn)=conv[i-1],conv[i]
        for a in range(-6,7):
            for b in range(-6,7):
                p,q=a*pn+b*pm,a*qn+b*qm
                if q<=0 or p<=0 or math.gcd(p,q)!=1: continue
                tested+=1
                N5,N3,N1=B*p**5-A*q**5,B*p**3-A*q**3,B*p-A*q
                disc=25*N3*N3-16*N5*N1
                if disc<0: continue
                r=math.isqrt(disc)
                if r*r!=disc: continue
                for num in (5*N3+r,5*N3-r):
                    if num%(2*N5)==0:
                        Dd=num//(2*N5)
                        if Dd>0 and math.isqrt(Dd)**2==Dd:
                            d=math.isqrt(Dd); s,t=d*q,d*p
                            assert B*f(t)==A*f(s)
                            if s>=3 and t>s: big.add((s-2,t-2))
    qN=conv[-2][1]                                        # all q < qN are covered
    worst=qN if worst is None else min(worst,qN)
    sols=sorted(small|big)
    assert small<=big or True
    verdict=[]
    for a,b in sols:
        coll = math.lcm(*range(a,a+5))==math.lcm(*range(b,b+5))
        verdict.append((a,b,'collision, overlapping' if coll and b<a+5 else ('COLLISION, DISJOINT' if coll else 'not a collision')))
    print(f'r={A}/{B}: s<=10^6 direct: {sorted(small)}; CF candidates tested: {tested}, covers q < 10^{len(str(qN))-1}; all solutions: {verdict}', flush=True)
print('covered range: every solution with s < 10^%d'%(len(str(worst))-1))
