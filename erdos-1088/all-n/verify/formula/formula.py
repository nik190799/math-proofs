# The finite part of Theorem 3 (Section 4.4): for n = 5, ..., 1000 every set of N = floor(8.8 n^3.75) points contains a good n-set.  Bounds for T from Lemmas R2, R3, R4.
# usage: formula.py ./rec                 Theorem 3 (A = 29, B = 3.2711, constant 8.8)
#        formula.py ./rec conditional     the remark in Section 4.5 (A = 27/2, B = 3, constant 5.1), which rests on a cited preprint
# All bounds are integers or fractions, rounded upwards; floating point numbers only choose parameters. The recursion is rec.cpp (all roundings upwards). The table of Section 1 is not used.
import sys
from fractions import Fraction as F
from math import isqrt,sqrt
sys.path.insert(0,'v/table'); from bounds import rec,Qmax
VERSION={'theorem':(F(29),F(32711,10000),F(88,10)),'conditional':(F(27,2),F(3),F(51,10))}      # A, B are the numbers rho, sigma of (R) in Section 4.2; then the constant of the formula
def setup(v,const=None):
    global A,B,CC; A,B,CC=VERSION[v]; CC=const or CC
    assert (v=='theorem' and B**3>=35) or v=='conditional'
def X_rich(N,J):                  # Lemma R2: J>=3, k>1 rational, delta = 2(aN/(k-1)^2+B) with a = 2A/27, J>delta
    best=None; a=F(2,27)*A; k0=sqrt(10*float(a)*N/J); assert J>=3
    for f in (.7,.8,.9,1.,1.1,1.25,1.5):
        k=1+F(max(1,round(k0*f*16)),16); d=J-2*(a*N/(k-1)**2+B)
        if d>0:
            x=2*a*k*N*N/d**2+B*N*k; x=-(-x.numerator//x.denominator)
            if best is None or x<best: best=x
    return best
def c_max(N,i):                   # Lemma R3: the largest possible number c_i of circles with at least i points; None if the lemma gives nothing
    D=(i+1)**2-4*N
    if D<=4: return None
    c=((i+1)-isqrt(D))//2; c=max(1,c-2)
    while c*(i+1-c)<=N:
        c+=1
        if 2*c>i+1: return None
    return c-1
def T_rich(N,X_rich=None):        # Lemma R4 with the best J0 from a list of values with gaps of about 2 per cent
    X_rich=X_rich or globals()['X_rich']; S=N*(N-1); ed=[]; J=max(3,int(N**.2))
    while J<N: ed.append(J); J=max(J+1,int(J*1.02))
    ed.append(N); m=len(ed); X=[None]*m; X[-1]=0; tail=0            # X_N = 0
    for t in range(m-2,-1,-1):    # tail >= sum of c_i over i>ed[t], and this sum is X_{ed[t]}
        if tail is not None:
            c=c_max(N,ed[t]+1); tail=None if c is None else tail+(ed[t+1]-ed[t])*c
        cand=[y for y in (X_rich(N,ed[t]),tail) if y is not None]; X[t]=min(cand) if cand else None
        if X[t] is None: break
    suf=0; best=None              # suf >= sum of X_I over I>ed[t], since X_I decreases in I
    for t in range(m-2,-1,-1):
        if X[t] is None: break
        suf+=(ed[t+1]-ed[t]-1)*X[t]+X[t+1]; v=((ed[t]-1)*S+(ed[t]+1)*X[t]+2*suf)//2
        if best is None or v<best: best=v
    return best
def N_of(n): p,q=CC.numerator,CC.denominator; return isqrt(isqrt(p**4*n**15//q**4))            # floor(CC n^3.75)
def failed(ns):
    J=[]
    for n in ns: N=N_of(n); T=T_rich(N); assert N>=5 and T is not None; J.append((N,n,T,Qmax(N,T)))
    r=rec(J,60,40); return [j[1] for j,x in zip(J,r) if not x],r.count(1),r.count(2)
if __name__=='__main__':
    v=sys.argv[2] if len(sys.argv)>2 else 'theorem'; setup(v); bad,p,q=failed(range(5,1001))
    print('%s: n = 5..1000 at floor(%s n^3.75): cases %d, recursion of Lemma 7 enough for %d, with Lemma 8 %d, failed %s'%(v,float(CC),p+q+len(bad),p,q,bad))
    if v=='theorem': print('N = floor(8.8 n^3.75) for n = 5..12:',[N_of(n) for n in range(5,13)])
    setup(v,F(83,10) if v=='theorem' else F(49,10)); low=failed(range(40,61))[0]; print('test with the smaller constant %s, n = 40..60: no conclusion for'%float(CC),low)
    if bad or p+q!=996 or not low: print('NOT CLOSED'); sys.exit(1)
    print('CLOSED: '+('Theorem 3 for 5 <= n <= 1000' if v=='theorem' else 'the conditional bound for 5 <= n <= 1000'))
