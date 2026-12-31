# The conditional values for n = 8, ..., 12 in the remark of Section 4.5. They rest on a cited preprint (crossing number at least e(e-3v)(2e-3v)/(27v^2) for e >= 3v).   usage: conditional_table.py ./rec
# Line bound: Lemma 5 (c) with the other cubic, exact. Circle bound: Lemma R2 and its sharper form with the function Psi; Psi is evaluated in ordinary floating point numbers with a margin of 1e-9.
import sys
import numpy as np
from fractions import Fraction as F
from math import comb,sqrt
import formula; from formula import rec,Qmax
formula.setup('conditional'); plain=formula.X_rich
WANT={8:6275,9:11474,10:19511,11:31392,12:45628}
def T_line(N):
    h=N//2; M0=comb(N,2)//h; assert M0*h==comb(N,2)
    def G(M,I): e=(I-M)/F(N); return N*e*(e-3)*(2*e-3)/27-F(M)*(M-1)/2+F(I)*(F(I)/N-1)/2
    lo,hi=M0+3*N,M0+40*N*(round(N**(1/3))+1)
    while hi-lo>1:
        m=(lo+hi)//2
        if G(M0,m)<=0: lo=m
        else: hi=m
    for add in (0,1,3,10,30,100):
        I0=hi+add; eps=F(1,1000); GI=G(M0,I0+eps)-G(M0,I0-eps); GM=G(M0+eps,I0)-G(M0-eps,I0); s=F(round(-GM/GI*10**8),10**8); b=I0-s*M0
        if not (s>=1 and b>=3*N): continue
        g=lambda M:G(M,I0+s*(M-M0)); y=[g(i) for i in range(4)]        # a cubic polynomial in M; it must be positive for all M >= 0
        c0=y[0]; d1=y[1]-y[0]; d2=y[2]-2*y[1]+y[0]; d3=y[3]-3*y[2]+3*y[1]-y[0]; c3=d3/6; c2=d2/2-d3/2; c1=d1-d2/2+d3/3
        assert all(c0+c1*x+c2*x*x+c3*x**3==g(x) for x in (4,7)); disc=18*c3*c2*c1*c0-4*c2**3*c0+c2*c2*c1*c1-4*c3*c1**3-27*c3*c3*c0*c0
        if c3>0 and c0>0 and disc<0: return h*I0
    sys.exit('NOT CLOSED: no line bound')
def Psi(q):        # upper bound of sup over e>=3 of e-q sqrt(h(e)): grid, left end for h, right end for e
    g=np.concatenate([[0.],np.geomspace(1e-3,20/q**2,3000)]); e=3+g; h=e*(e-3)*(2*e-3)/27
    return max(3.,float((e[1:]-q*np.sqrt(h[:-1])).max()))*(1+1e-9)
def X_best(N,J):
    y=[x for x in [plain(N,J)] if x is not None]
    for f in np.linspace(.6,1.5,19):
        k=1+sqrt(10*N/J)*f; d=(J-2*Psi(sqrt(2/N)*(k-1)))*(1-1e-9)
        if d>0: y.append(int(k*N*Psi(d/sqrt(N))*(1+1e-9))+1)
    return min(y) if y else None
def ok(n,N):
    T=T_line(N)
    if n>=11: T=min(T,formula.T_rich(N,X_best))
    return rec([(N,n,T,Qmax(N,T))],600,200)[0]>0
bad=0
for n,N in WANT.items(): a,b=ok(n,N),ok(n,N-1); bad+=not a; print(n,'N =',N,'closed' if a else 'NOT CLOSED','; N-1',b,flush=True)
print('NOT CLOSED' if bad else 'CLOSED: the five conditional values'); sys.exit(bad>0)
