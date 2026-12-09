import math
from collections import Counter
P=lambda a:a*(a+1)*(a+2)*(a+3)*(a+4)
# 1. ratio P/L depends only on a mod 2^? * 3^? -> check period
D={}
for a in range(1,200000):
    d=P(a)//math.lcm(*range(a,a+5))
    D.setdefault(a%144,set()).add(d)
assert all(len(s)==1 for s in D.values())
dm={r:next(iter(s)) for r,s in D.items()}
per=[p for p in (8,16,24,48,72,144) if all(dm[r]==dm[r%p] for r in dm)]
print('P/L depends on a mod', per[0], ':', sorted(Counter(dm[r] for r in range(per[0])).items()))
print('divisor by residue:', [dm[r] for r in range(per[0])])
# 2. ratios needed for a collision L(a)=L(b), a<b: P(b)/P(a)=d(b)/d(a) > 1
ds=sorted(set(dm.values()))
from fractions import Fraction as F
rat=sorted({F(y,x) for x in ds for y in ds if y>x})
print('possible ratios P(b)/P(a):',[str(r) for r in rat])
# 3. collision search
N=2*10**6; seen={}; hits=[]
for a in range(1,N):
    L=math.lcm(a,a+1,a+2,a+3,a+4)
    if L in seen: hits.append((seen[L],a,L))
    else: seen[L]=a
print('collisions with block start <',N,':',hits)
