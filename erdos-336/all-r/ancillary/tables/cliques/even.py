from math import gcd
from itertools import combinations
def run(n):
  N=n//2
  def c(x): x%=n; return min(x,n-x)
  units=[t for t in range(1,N+1) if gcd(t,n)==1]
  g2=[t for t in range(1,N+1) if gcd(t,n)==2]
  def uu(a,b):
    q=b*pow(a,-1,n)%n
    S={1,3}
    if gcd(3,n)==1: S.add(pow(3,-1,n))
    if N%2==0: S.add(1+N)
    return c(q) in {c(s) for s in S}
  def ug(a,e):
    q=e*pow(a,-1,n)%n
    ok = c(q)==c(2)
    if N%2==1 and c(q)==c(N+1): ok=True
    if (3*q-2)%n==0 or (3*q+2)%n==0: ok=True
    return ok
  def compat(x,y):
    gx,gy=gcd(x,n),gcd(y,n)
    if gx==1 and gy==1: return uu(x,y)
    if gx==1: return ug(x,y)
    if gy==1: return ug(y,x)
    return x==y
  V=[v for v in units+g2 if v==1 or compat(1,v)]
  # shapes
  shapes=[]
  for t in units:
    shapes += [{c(t),c(t+N)},{c(t),c(t+N),c(2*t)},{c(t),c(2*t)},{c(t),c(2*t),c(3*t)},{c(2*t),c(3*t),c(3*t+N)}]
  bad=[]
  others=[v for v in V if v!=1]
  for k in range(1,len(others)+1):
    for S in combinations(others,k):
      S2=set(S)|{1}
      if all(compat(x,y) for x,y in combinations(S2,2)) and not any(S2<=sh for sh in shapes):
        bad.append(sorted(S2))
  return bad
res={}
for n in range(26,2001,2):
  if n%3==0: pass
  b=run(n)
  if b: res[n]=b[:3]
print(res)
