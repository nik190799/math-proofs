# affine normal form of families with one real parameter; reads the FAMILY lines from the files given
import re,sys
from math import gcd
def canon(S):
    best=None;n=len(S)
    for o in range(n):
        for p in range(n):
            if p==o: continue
            a=(S[p][0]-S[o][0],S[p][1]-S[o][1])
            for q in range(n):
                b=(S[q][0]-S[o][0],S[q][1]-S[o][1]); D=a[0]*b[1]-a[1]*b[0]
                if D==0: continue
                s=1 if D>0 else -1; g=abs(D); L=[]
                for v in S:
                    x=v[0]-S[o][0];y=v[1]-S[o][1]; u=s*(x*b[1]-y*b[0]);w=s*(a[0]*y-a[1]*x); g=gcd(g,gcd(u,w)); L.append((u,w))
                D=abs(D)//g
                if best is not None and D>best[0]: continue
                T=(D,tuple(sorted((u//g,w//g) for u,w in L)))
                if best is None or T<best: best=T
    return best
fam=set()
for fn in sys.argv[1:]:
    for l in open(fn):
        if l.startswith('FAMILY'): fam.add(tuple(sorted(tuple(map(int,t.split(','))) for t in re.findall(r'\(([-\d,]+)\)',l))))
res={}
for S in fam:
    if len(S)<int(__import__("os").environ.get("NP","12")): continue
    c=canon(S); res.setdefault(c,0); res[c]+=1
for c in sorted(res): print(c[0],*('%d,%d'%p for p in c[1]))
sys.stderr.write('%d raw, %d normal forms\n'%(len(fam),len(res)))
