# every denominator factors into NOZERO and SPECIAL curves only
from names import *; from curves import NOZERO,SPECIAL,P
import collections
T,S=systems(); H=collections.Counter()
N={str(P(k)) for k in NOZERO|SPECIAL|{'A + B'}}
for s in S:
    D,_=solve([row(x) for x in conds(s)[:3]])
    for p,_ in D.factor()[1]:
        H[str(p)]+=1; assert str(p) in N,(s,p)
print('denominator factors',dict(H))
