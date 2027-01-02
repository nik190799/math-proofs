# lines.py a0..a4: for every special line x=c the largest number of points of S on it far out (height >= 60 w, both sides together), Lemma 13. Output "CAPL=2c:cap,..", cap 6: no statement.
import sys
from itertools import combinations
from fractions import Fraction as F
A=[F(int(x)) for x in sys.argv[1:6]];dd=lambda q:{abs(x-y) for x,y in combinations(q,2)}
T=[t for t in combinations(A,3) if len(dd(t))==3]
def cap(c):
    U=[t for t in T if len({abs(x-c) for x in t})==3]   # no two points symmetric about c
    if not U:return 6
    # (alpha) one delta=(t-c)^2-(s-c)^2, not 0, that is possible in all T
    if any(x and all(any((t-c)**2-(s-c)**2==x for t in p for s in p) for p in U) for x in {(t-c)**2-(s-c)**2 for t in A for s in A}):return 6
    beta={d for d in dd(A) if all(d in dd(p) for p in U)}                       # (beta) one distance d in all d(T)
    gamma=any(all(any(abs(t-c)==r for t in p) for p in U) for r in {abs(t-c) for t in A})   # (gamma) one value |t-c| in all T
    if beta and gamma:return 2 if beta<={1,3} else 6
    if beta:return min(6,max(2,max(r for r in range(1,7) for s in combinations(range(int(A[4]-A[0])+1),r) if all(y-x in beta for x,y in combinations(s,2)))))
    return 4 if gamma else 2
print("CAPL="+",".join(f"{int(2*c)}:{cap(c)}" for c in sorted({(x+y)/2 for x,y in combinations(A,2)})))
