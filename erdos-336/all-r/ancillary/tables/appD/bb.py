from fractions import Fraction as Fr
from math import gcd
def T(r): return r*(r+4)//3
def cdiv(a,b): return -((-a)//b)
def ceilF(x): return -((-x.numerator)//x.denominator)
def run(even, mode1=False, N=700):
  last={}; side={}
  for m in range(4):
    lam3 = max(4-m,m) if mode1 else max([9,8,8,7][m],m)
    sa=1+2*lam3; sg=1+4*lam3
    for n in range(24 if even else 23, N, 2):
      if even!= (n%2==0): continue
      r=n+m; tgt=T(r)+n-r
      K = n//2-1 if even else (n+1)//2
      worst=-1; sidefail=False
      for A in range(1,(n+1)//2):
        if 2*A>=n: break
        if gcd(A,n)!=1: continue
        if even and A%2==0: continue
        D=2*A*sa
        I=cdiv(K*(n-2*A),n)
        if even:
          Mb = r + Fr(K*2*A*(n-2*A),n) + n
          sbM = K*(m+2) + Fr(K,n)*(Fr(n*n,2)+D) + n + r + 1
          P = sbM + ceilF((Mb+r)/n)
        else:
          sbM = K*(m+2) + Fr(K,n)*(Fr(n*n,2)+D) + (n+m+1) + r + 1
          P = sbM + cdiv(2*r+2*A*I,n)
        if A <= m+1+sa:
          P=max(P, K*(m+2+A+sa)+r+1+cdiv(2*r+2*A*K,n))
        c=P
        y=cdiv(n-sg,2)
        if y<=2*A+m+1: c=max(c, K*(m+2+n-y)+r+1+cdiv(2*r+K*(n-2*A),n))
        x=y
        if x<=n-2*A+m+1: c=max(c, K*(m+2+n-x)+r+1+cdiv(2*r+2*A*K,n))
        worst=max(worst,c)
      bad = worst>tgt
      sc = not (n>=6*sa and n>4*(m+1+sa))
      if bad: last[m]=(n,r)
      if sc: side[m]=(n,r)
  return last, side
print("BB odd", run(False))
print("BB even", run(True))
print("BB even mode1", run(True,True))
