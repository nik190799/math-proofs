"""Exact check of (E1)-(E4) of proof-quadrilaterals-even-two-thirds.md, for t = floor(c k^(2/3)), all even k <= KMAX with t >= 1.
Only integers and Fractions; prints for each c the last even k that fails."""
import sys
from fractions import Fraction as Fr
ALPHAS=[40,45,38,42,36,44,34,46,32,47,48,30,49,28,26,24,22,20]     # A* = (a/100) k^2
def tval(k,p,q):
    N=p**3*k*k//q**3; t=int(round(N**(1/3)))
    while t**3>N: t-=1
    while (t+1)**3<=N: t+=1
    return t
def ok(k,t,a):
    K=k+1; T=t*K; n=k*k+k+1-t; As=Fr(a*k*k,100); Lam=t*t*(k-t+3)-t; A0=t*(k+t)
    p=1+T/As; x=t+1+(t*(t+1)*k+2*t*t)/As; z=p*p+k*x/As
    if n-k*k/z > As+T: return False                                  # (E1)
    G=n*(k+1-4*t); d1=G-2*K*max(A0,As)
    if d1<=0: return False                                           # (E2)
    d2=G-2*K*max(A0,Fr(n*Lam)/d1)
    if d2<=0: return False                                           # (E3)
    M=Fr(n*Lam)/d2; ls=T+M; W=ls*(K+1)*M/n; R=n-2*ls-M-t*t+t
    if R > W+d2/(4*(K+1)): return True                               # (E4)
    Y=R-W; return Y>0 and Y*Y>ls*Lam                                 # (E4'), uses X+W
if __name__=='__main__':
    KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 10**6
    good=True
    for p,q,start in ((1,8,2),(1,2,404),(7,10,1068),(4,5,5362)):
        last=40; worst=0; num=0
        for k in range(2,KMAX+1,2):
            t=tval(k,p,q)
            if t<1: continue
            num+=1
            if ok(k,t,last): continue
            for a in ALPHAS:
                if ok(k,t,a): last=a; break
            else: worst=k
        good=good and worst<start
        print(f'c={p}/{q}: tested {num} even k <= {KMAX}, last failure {worst or "none"}, claimed from {start}',flush=True)
    print('PASS' if good else 'FAIL')
