exec(open('nounit.py').read().split('viol=0')[0])
from math import gcd
def brute(n,e,h):
    for s in range(2*n):
        for x in range(s+1):
            if len({(i*e+j*h)%n for i in range(x+1) for j in range(s-x+1)})==n: return s
bad=0
for n in (24,30,36):
    for e in range(1,n):
        if gcd(e,n)!=2: continue
        for h in range(1,n):
            if gcd(h,n)!=3: continue
            if pairK(n,e,h)!=brute(n,e,h): bad+=1
print("bad",bad)
