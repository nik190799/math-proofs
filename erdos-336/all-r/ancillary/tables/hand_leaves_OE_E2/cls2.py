import sys
from math import gcd
from collections import Counter
exec(open('cls.py').read().split('nc=Counter()')[0])
def typ(n,c):
    t=[]
    for name,(q,s) in {'c=±3':(1,3),'3c=±1':(3,1),'2c=±3':(2,3),'3c=±2':(3,2),'3c=±3':(3,3)}.items():
        if (q*c-s)%n==0 or (q*c+s)%n==0: t.append(name)
    g=gcd(c,n)
    if g==n//3 and n%3==0: t.append('gcd n/3')
    if g==3: t.append('gcd3')
    return tuple(t)
cnt=Counter(); other=[]
for line in open(sys.argv[1]):
    r,n,m,c,K,C,tg=map(int,line.split())
    if core(n,c) or m>3: continue
    t=typ(n,c)
    cnt[(t,m if 'gcd n/3' in t or 'gcd3' in t else 'm<=3')]+=1
    if not t: other.append(line.strip())
for k,v in sorted(cnt.items(),key=str): print(k,v)
print('untyped',len(other),other)
