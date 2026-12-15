import sys
from math import gcd
from collections import Counter, defaultdict
def core(n,c):
    c%=n
    if n%2==1:
        h=pow(2,-1,n)
        return c in {1,n-1,2,n-2,h,n-h}
    S={1,n-1,(1+n//2)%n,(n-1+n//2)%n,2,n-2,n//2}
    if n%4==2: S|={(n//2+1)%n,(n-n//2-1)%n}
    return c in S
nc=Counter(); ex=defaultdict(set); mx=0
byr=Counter()
for line in open(sys.argv[1]):
    r,n,m,c,K,C,t=map(int,line.split())
    if core(n,c): continue
    if m<=3: nc['m<=3']+=1; byr[(r<=int(sys.argv[2]))]+=1; continue
    ex[(r,n,m)].add(c)
print(nc, byr)
for k in sorted(ex): print(k, sorted(ex[k]))
