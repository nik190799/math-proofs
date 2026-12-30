# Lemma 12: a circle contains at most 20 points of a 5-free set S (the regular 20-gon is 5-free, so 20 is attained).
# n points p_0,...,p_{n-1} in cyclic order. A half-open half circle has <=11 points (its points unrolled form a 5-free set on a line), so the opposite one, and
# hence every half-open half circle, has >=n-11. So [p_i,p_i+half) contains n-11 consecutive points, and their gaps are proportional to those of one of the
# integer sets with n-11 points (complete list of line.cpp, 10 or 11 points; both orientations). usage: circle.py line.txt 21, circle.py line.txt 22
import sys,hashlib,itertools as I
from fractions import Fraction as F
from math import gcd
n=int(sys.argv[2]); k=n-11
if k not in(10,11): sys.exit('NOT CLOSED: n = 21 or 22')
if hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest()!='0079d0f1792daf301d4dda9545dc3187fabb2494b5b1893a41ea63f1aa650738': sys.exit('NOT CLOSED: wrong list')
Z={tuple(map(int,l.split()[1:])) for l in open(sys.argv[1]) if l[0]=='Z' and len(l.split())==k+1}; W=set()
for z in Z:
    g=tuple(b-a for a,b in zip(z,z[1:])); W|={g,g[::-1]}
m=k-1; nxt={}   # first m-1 gaps up to scale -> possible last gaps
def prim(g):
    x=0
    for a in g:x=gcd(x,a)
    return tuple(a//x for a in g),x
for g in W:
    h,x=prim(g[:-1]); nxt.setdefault(h,set()).add(F(g[-1],x))
def isw(g):   # g rational gaps: is it proportional to a listed window
    L=1
    for a in g:L=L*a.denominator//gcd(L,a.denominator)
    return prim([int(a*L) for a in g])[0] in W
W={prim(g)[0] for g in W}; found=set(); nodes=0
def rec(g):
    global nodes; nodes+=1
    if len(g)==n:
        if all(isw([g[(i+j)%n] for j in range(m)]) for i in range(n)):
            L=1
            for a in g:L=L*a.denominator//gcd(L,a.denominator)
            c=prim([int(a*L) for a in g])[0]; found.add(min(tuple(c[i:]+c[:i]) for i in range(n)))
        return
    t=g[len(g)-m+1:]; L=1
    for a in t:L=L*a.denominator//gcd(L,a.denominator)
    h,x=prim([int(a*L) for a in t])
    for e in nxt.get(h,()): rec(g+[e*F(x,L)])
for w in W: rec([F(a) for a in w])
bad=0
for c in sorted(found):
    M=sum(c); p=[0]
    for a in c[:-1]:p.append(p[-1]+a)
    r=None
    for q in I.combinations(p,5):
        if len({min(b-a,M-b+a) for a,b in I.combinations(q,2)})==10: r=q;break
    print("n",n,"gaps",c,"circumference",M,"good five",r); bad+=r is None
print("n",n,"windows",len(W),"nodes",nodes,"cyclic candidates",len(found),"5-free among them",bad)
if (n,len(found),len(Z),bad) not in ((22,1,1,0),(21,4,9,0)): sys.exit('NOT CLOSED')
print('CLOSED: no circle with',n,'points')
