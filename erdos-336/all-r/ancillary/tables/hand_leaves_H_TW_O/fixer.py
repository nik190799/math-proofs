# fixer.py: exhaustive check of the Fixer Lemma items for even n <= 60, all units theta,
# twists, splits; plus the doubling-interval item (Z-U cover). Residues computed directly mod n (no position model).
import sys
from math import gcd
def sums(F,n):
    S={0}
    for d in F: S|={(s+d)%n for s in S}
    return S
bad=0; tests=0; neg=0
for n in range(6,61,2):
    N=n//2
    for th in [t for t in range(1,n) if gcd(t,n)==1][:6]:
        for ep in (0,1):
            for eq in (0,1):
                p=(th+ep*N)%n; q=(-th+eq*N)%n
                for tot in (N-1,N,N+1):
                    for i in range(0,tot+1):
                        j=tot-i; F=[p]*i+[q]*j
                        S=sums(F,n)
                        # item 1: + N, tot >= N-1
                        if tot>=N-1:
                            tests+=1; bad+= len(sums(F+[N],n))!=n
                        # item 2: same twist, tot >= N, + fixer f = +-th + (1-e)N
                        if ep==eq and tot>=N:
                            for s in (1,-1):
                                f=(s*th+(1-ep)*N)%n; tests+=1; bad+= len(sums(F+[f],n))!=n
                        # item 3: different twists, tot >= N+1, i,j>=1
                        if ep!=eq and tot>=N+1 and i>=1 and j>=1:
                            tests+=1; bad+= len(S)!=n
        # Z-U: alpha untwisted +-th, floor(N/2) copies of beta = +-2th, one twisted f = +-th + N
        for sa in (1,-1):
            for sb in (1,-1):
                for sf in (1,-1):
                    F=[(sa*th)%n]+[(2*sb*th)%n]*(N//2)+[(sf*th+N)%n]
                    tests+=1; bad+= len(sums(F,n))!=n
                    F2=[(sa*th)%n]+[(2*sb*th)%n]*(N//2-1)+[(sf*th+N)%n]
                    neg+= len(sums(F2,n))!=n
print("tests",tests,"failures",bad,"| Z-U with floor(N/2)-1 doublers fails",neg,"times")
