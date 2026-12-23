# Cross-check: all primitive tame integer 5-sets with least element 0 and greatest at most 40, not symmetric.
import itertools as I
from math import gcd
from functools import reduce
def tame4(q):
    d=[abs(a-b) for a,b in I.combinations(q,2)]; return len(set(d))<6
s=set()
for M in range(4,41):
    for m in I.combinations(range(1,M),3):
        T=(0,)+m+(M,)
        if reduce(gcd,T)!=1: continue
        if all(tame4(q) for q in I.combinations(T,4)):
            g=[b-a for a,b in zip(T,T[1:])]
            if g==g[::-1]: continue
            R=tuple(M-x for x in T[::-1]); s.add(min(T,R))
print(len(s)); print(sorted(s))
