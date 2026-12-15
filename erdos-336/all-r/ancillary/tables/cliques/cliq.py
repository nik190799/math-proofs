from itertools import combinations
from math import gcd
def cls(x,n): x%=n; return min(x,n-x)
bad={}
for n in range(23,402,2):
  if n%3==0: continue
  i2=pow(2,-1,n); i3=pow(3,-1,n)
  R={cls(v,n) for v in (1,2,i2,3,i3,3*i2,2*i3)}
  def comp(x,y): return cls(y*pow(x,-1,n),n) in R
  nb=[c for c in R if c!=1]
  units=[t for t in range(1,n) if gcd(t,n)==1]
  shapes=[]
  for t in units:
    shapes.append({cls(t,n),cls(2*t,n),cls(3*t,n)}); shapes.append({cls(2*t,n),cls(3*t,n),cls(6*t,n)})
  cnt=0
  for k in range(1,len(nb)+1):
    for S in combinations(nb,k):
      S2=set(S)|{1}
      if all(comp(x,y) for x,y in combinations(S2,2)):
        if not any(S2<=sh for sh in shapes): cnt+=1
  if cnt: bad[n]=cnt
print(bad)
