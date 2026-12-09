# Solve p^3 - 2q^3 = c for c | 6 (certified, unconditional: thueinit flag=1),
# then recover all integer points of x^3 - x = 2y^3 - 2y via x=d p, y=d q, d^2 = (p-2q)/(p^3-2q^3).
import cypari2; pari=cypari2.Pari()
T=pari('thueinit(t^3-2,1)')   # flag 1 = certify unconditionally
sols=set()
for c in [1,-1,2,-2,3,-3,6,-6]:
    S=pari.thue(T,c)
    S=[(int(s[0]),int(s[1])) for s in S]
    print('p^3-2q^3 =',c,':',S)
    for p,q in S:
        M=p-2*q
        if M % c==0 and M//c>0:
            import math; d2=M//c; d=math.isqrt(d2)
            if d*d==d2: sols.add((d*p,d*q))
# add points with x=0 or y=0 (d=gcd undefined-ish cases handled separately)
for x in range(-2,3):
    for y in range(-2,3):
        if x**3-x==2*y**3-2*y: sols.add((x,y))
sols=sorted(sols); print('ALL integer points:',sols)
assert all(x**3-x==2*y**3-2*y for x,y in sols)
