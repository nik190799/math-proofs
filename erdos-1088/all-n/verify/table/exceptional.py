# all exceptional t of the families in a file (lines "k:m ..."), as integer sets; prints those whose points are different and that are 6-free
import sys
from fractions import Fraction as F
from itertools import combinations as Co
from math import gcd
out=set()
def nrm(S):
    g=0
    for x in S: g=gcd(g,x-S[0])
    a=tuple((x-S[0])//g for x in S); b=tuple((S[-1]-x)//g for x in reversed(S)); return min(a,b)
def good(s):
    d=set()
    for a,b in Co(s,2):
        if b-a in d: return False
        d.add(b-a)
    return True
for l in open(sys.argv[1]):
    X=[tuple(map(int,w.split(':'))) for w in l.split()]
    f={(a[0]-b[0],a[1]-b[1]) for a in X for b in X if a!=b}; s={(a[0]+b[0],a[1]+b[1]) for a in X for b in X}
    E={F(0)}
    for S in (f,s):
        dm={}
        for k,m in S: dm.setdefault(m,set()).add(k)
        for m1 in dm:
            for m2 in dm:
                if m1>m2:
                    for t in {F(k2-k1,m1-m2) for k1 in dm[m1] for k2 in dm[m2]}: E.add(t)
    for t in E:
        Q=sorted({k*t.denominator+m*t.numerator for k,m in X})
        if len(Q)==len(X): out.add(nrm(Q))
n=0
for P in sorted(out):
    if any(good(c) for c in Co(P,6)): continue
    n+=1; print('P',*P)
sys.stderr.write('%d exceptional sets, %d of them 6-free\n'%(len(out),n))
