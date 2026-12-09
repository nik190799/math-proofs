# Triage for k=5. With s=a+2, t=b+2: P(a)=f(s), f(x)=x^5-5x^3+4x (odd).
# B f(t) = A f(s), u=t/s, v=s^2  =>  (B u^5-A) v^2 - 5(B u^3-A) v + 4(B u-A) = 0
# discriminant: w^2 = 9B^2 u^6 + 16AB u^5 - 50AB u^3 + 16AB u + 9A^2   (genus 2 quotient D_r)
import math, sys, signal
from fractions import Fraction as Fr
import cypari2; pari=cypari2.Pari(); pari.allocatemem(4*10**9)
f=lambda x:x**5-5*x**3+4*x
def sext(A,B): return [9*A*A,16*A*B,0,-50*A*B,0,16*A*B,9*B*B]  # coeffs u^0..u^6
def val(c,p,q): return sum(ci*p**i*q**(6-i) for i,ci in enumerate(c))
# sanity: identity check on random integer points of the surface relation
for (A,B) in [(6,1)]:
    s,t=3,4; assert B*f(t)==A*f(s)           # blocks 1-5 and 2-6 (overlapping collision)
    w2=val(sext(A,B),t,s); assert math.isqrt(w2)**2==w2
print('map verified on the known collision (1,2)')
R=[(4,3),(3,2),(2,1),(3,1),(4,1),(6,1),(12,1)]
for A,B in R:
    c=sext(A,B)
    pol=pari('Pol(%s)'%str(c[::-1]))
    disc=pari.poldisc(pol); irr=pari.polisirreducible(pol)
    # rational points with small height on D_r
    us=set()
    for q in range(1,61):
        for p in range(-60,61):
            if math.gcd(p,q)==1:
                w2=val(c,p,q)
                if w2>=0 and math.isqrt(w2)**2==w2: us.add(Fr(p,q))
    # integer solutions of B f(t)=A f(s), 3<=s<=2e5 (nontrivial ones)
    g=pari.genus2red(pol); cond=g[0]
    print(f'r={A}/{B}: sextic irreducible={bool(irr)}, conductor (genus2red)={cond}, u-values of rational points (h<=60): {sorted(us)}')
    sys.stdout.flush()
