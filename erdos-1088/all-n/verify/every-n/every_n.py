# Checks the finite part of Theorem 3 and the table (Section 4). Exact integers here; the recursion is rec.cpp (all roundings upwards).
# Usage: python3 every_n.py ./rec
import subprocess,sys
from math import comb as C, isqrt
from fractions import Fraction as F
REC=sys.argv[1]
def rec(jobs,cells,keep):
    o=subprocess.run([REC,str(cells),str(keep)],input=''.join('%d %d %d %d\n'%j for j in jobs),capture_output=True,text=True).stdout.split()
    if len(o)!=len(jobs) or not set(o)<={'0','1','2'}: sys.exit("REFUSED: rec gave no complete answer")
    return [int(x) for x in o]                                  # 0 no conclusion, 1 plain recursion, 2 recursion with variance
def cbrt_up(x):
    lo,hi=0,1<<(x.bit_length()//3+2)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3>=x: hi=m
        else: lo=m
    return hi
def cubic_ok(N,M0,I0,s):    # is G(M,I0+s(M-M0)) > 0 for all M>=0 ?  58N^2 G as a cubic in M; a=s-1, b=I0-s*M0
    a=s-1; b=I0-s*M0
    if not(a>0 and b>=N): return False
    c3=2*a**3; c2=6*a*a*b+29*N*s*s-29*N*N; c1=6*a*b*b+58*N*s*b-29*N*N*s+29*N*N; c0=2*b**3-70*N**3+29*N*b*b-29*N*N*b
    disc=18*c3*c2*c1*c0-4*c2**3*c0+c2*c2*c1*c1-4*c3*c1**3-27*c3*c3*c0*c0
    return c0>0 and disc<0  # one real root, and it is negative
def Tmax(N,L=None):         # Lemma 5: upper bound for the number of (apex, equal pair)
    h=N//2; M=C(N,2)//h; assert M*h==C(N,2)
    c=[F(M,2)+F(isqrt((M*M+4*M*N*(N-1))*10**6)+1,2000)]
    if L: c.append(F(L*M))
    G=lambda I:F((I-M)**3,29*N*N)-F(35*N,29)+F(I*(I-N),2*N)-F(M*(M-1),2)
    lo=max(M,N); hi=M+3*cbrt_up((N*M)**2)+5*N
    if G(lo)<=0:
        while hi-lo>1:
            m=(lo+hi)//2
            if G(m)<=0: lo=m
            else: hi=m
        for add in (0,1,3,10,30):
            I0=hi+add; e=3*F((hi-M)**2,29*N*N); s=(e+M-F(1,2))/(e+F(hi,N)-F(1,2)); s=F(round(s*10**8),10**8)
            if cubic_ok(N,M,F(I0),s): c.append(F(I0)); break
    return min(C(N,3),int(h*min(c)))
def Qmax(N,T): return (N*(2*T+N*(N-1))-2*N*(N-1))//8-T
def works(N,n,L=None): T=Tmax(N,L); return rec([(N,n,T,Qmax(N,T))],300,200)[0]>0
def least(n,L=None):
    lo,hi=n,2*n
    while not works(hi,n,L): lo,hi=hi,2*hi
    while hi-lo>1:
        m=(lo+hi)//2
        if works(m,n,L): hi=m
        else: lo=m
    return hi
def line(n):
    N=n
    while True:
        T=sum(min(i-1,N-i) for i in range(1,N+1)); Q=sum(min(i-1,N-j) for i in range(1,N+1) for j in range(i+1,N+1))
        if rec([(N,n,T,Q)],200,150)[0]: return N
        N+=1
J=[]
for n in range(5,1001):
    N=isqrt(isqrt(14**4*n**18//10**4))                          # floor(1.4 n^4.5)
    T=Tmax(N); J.append((N,n,T,Qmax(N,T)))
r=rec(J,60,40); bad=[j[1] for j,x in zip(J,r) if not x]
print("n = 5..1000 at floor(1.4 n^4.5): cases",len(r),"plain",r.count(1),"with variance",r.count(2),"failed",bad)
if bad: sys.exit("NOT CLOSED")
l=line(6); t={6:least(6,l-1)}; print("six on a line: any",l,"points suffice")
for n in range(7,13): t[n]=least(n)
print("table",t)
if t!={6:1651,7:3937,8:8136,9:15191,10:26261,11:42743,12:66310}: sys.exit("NOT CLOSED")
print("CLOSED: table and n = 5..1000")
