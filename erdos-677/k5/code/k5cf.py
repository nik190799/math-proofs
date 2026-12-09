# Near-miss search for k=5 via continued fractions.
# B f(t) = A f(s), t=dp, s=dq, gcd(p,q)=1:  N5 D^2 - 5 N3 D + 4 N1 = 0, D=d^2,
# N_j = B p^j - A q^j.  Large solutions force |p/q - alpha| < k/q^2 with alpha=(A/B)^(1/5),
# so (p,q) = a*(p_n,q_n) + b*(p_{n-1},q_{n-1}) with small a,b (Worley). We test |a|,|b| <= 5.
import math, cypari2
pari=cypari2.Pari(); pari.allocatemem(2*10**9); pari.set_real_precision(2300)
f=lambda x:x**5-5*x**3+4*x
LIM=10**1000
for A,B in [(4,3),(3,2),(2,1),(3,1),(4,1),(6,1),(12,1)]:
    cf=[int(x) for x in pari('contfrac((%d/%d)^(1/5))'%(A,B))]
    conv=[(1,0)]; p0,q0,p1,q1=1,0,cf[0],1; conv.append((p1,q1))
    for a in cf[1:]:
        p0,q0,p1,q1=p1,q1,a*p1+p0,a*q1+q0
        if q1>LIM: break
        conv.append((p1,q1))
    assert q1>LIM, 'not enough precision'
    sols=set(); tested=0
    for i in range(1,len(conv)):
        (pm,qm),(pn,qn)=conv[i-1],conv[i]
        for a in range(0,6):
            for b in range(-5,6):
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
                        D=num//(2*N5)
                        if D>0 and math.isqrt(D)**2==D:
                            d=math.isqrt(D); s,t=d*q,d*p
                            assert B*f(t)==A*f(s)
                            if s>2: sols.add((s-2,t-2))
    print(f'r={A}/{B}: {len(conv)} convergents (q up to 10^{len(str(conv[-1][1]))-1}), {tested} candidates, largest partial quotient {max(cf[:len(conv)])}; solutions (a,b) with a>=1: {sorted(sols)}')
