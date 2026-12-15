# GP exact-K table (own code)
import sys
from math import gcd
def T(r): return r*(r+4)//3
def cd(a,b): return -(-a//b)
exc=[]
for r in range(16,400):
    for n in range((r+3)//2+1, r+1):
        tgt=T(r)+n-r
        for x in range(4, n//4+1):
            Ks=[]
            if n%x==0: Ks.append(('N',n//x+x-2))
            Ks.append(('U',x+cd(n,x)-2))
            for typ,K in Ks:
                C=K*(r+1)+cd((K+1)*r,n)
                if C>tgt: exc.append((r,n,x,typ,C-tgt))
print("GP exact-K failures r=16..399:",exc)
print("N-type failures:",[e for e in exc if e[3]=='N'])
