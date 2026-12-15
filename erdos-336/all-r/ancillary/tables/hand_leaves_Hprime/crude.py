# H' crude cases (Nbar, Ubar) with fixer 3N: C = (K+1)(r+1) + ceil((K r + 3N + r)/n); and the S2bar closed form
# (N-1)(r+2-N) + (N+1)^2/4 + 1.5r + 5 + 1 against T+n-r, every even n with 2n > r+3, 3N <= r.
from math import ceil
def T(r): return r*(r+4)//3
lastc=None; lasts=None
for r in range(16,3001):
    for n in range(2,r+1,2):
        if 2*n<=r+3: continue
        N=n//2
        if 3*N>r: continue
        tg=T(r)+n-r
        Ks=[N//g+g-2 for g in range(2,N//2+1) if N%g==0]+[c-1+(-(-N//c))-1 for c in range(2,N//2+1)]
        for K in Ks:
            C=(K+1)*(r+1)+(-(-(K*r+3*N+r)//n))
            if C>tg: lastc=r
        S2=(N-1)*(r+2-N)+(N+1)**2/4+1.5*r+5+1
        if S2>tg: lasts=r
print("crude Nbar/Ubar last failure r =",lastc,"; S2bar closed form (+1) last failure r =",lasts)
