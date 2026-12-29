# test of symmetric.py: at all integer ratios a<b<d<=24 on none of the 254 lines, and at those with 25<=d<=71 where some pair
# has all its conditions fulfilled (test_ratios.txt), every place that the exact program of Lemma 11 finds must be
# one of the 16 generic places or the intersection of a pair whose conditions all hold
import os,sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../five')
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
import itertools as I, sympy as sp
from math import gcd
from off_line import analyse
import hashlib
for f,h in (('curves.txt','03947d3e1b3951b378ab72257fe16a8d05199b0387806a86758147d90784d231'),('places.txt','444571ac2eb6b9516645bf8c4b099a2b18a520dbb54d6616eb775b298036b31d'),
            ('deglines.txt','3b9ef8c74c8a8c67bbe9797a4fa647779898abd0c1f063e8b001c97b9d32ae64')): need(hashlib.sha256(open(f,'rb').read()).hexdigest()==h,f)
L=open('curves.txt').read().split('\n'); np_,nq=map(int,L[0].split()); pol=[]
for l in L[1:np_+1]:
    v=list(map(int,l.split()))[1:]; pol.append([v[i:i+4] for i in range(0,len(v),4)])
k=np_+1; pr=[]
for _ in range(nq):
    m=int(L[k]); pr.append([list(map(int,L[k+1+i].split()))[1:] for i in range(m)]); k+=1+m
C=set(l.strip() for l in open(HERE+'/lines205.txt'))
C|=set(l.strip() for l in open('deglines.txt')); s=sp.symbols('a b d'); C=[tuple(int(sp.sympify(f).coeff(x)) for x in s) for f in C]
from fractions import Fraction as F
def lin(v): return tuple(map(int,v))
CU=[]
for l in open('places.txt'):
    w=l.split(); o=[]
    while w:
        n=4 if w[0]=='L' else 7; o.append((w[0],lin(w[1:4]),lin(w[4:n]))); w=w[n:]
    need(len(o)==2,'places'); CU.append(o)
need(len(CU)==16+len(pr),'places')
def point(o,r):   # intersection: abscissa and square of the height
    e=lambda v:sum(x*y for x,y in zip(v,r))
    c,q=sorted(o,key=lambda c:c[0]); m,R=e(c[1]),e(c[2])
    if q[0]=='L': u=F(e(q[1]))
    else: n,T=e(q[1]),e(q[2]); u=F(n*n-T*T-m*m+R*R,2*(n-m))
    return u,R*R-(u-m)**2
n=0; mx=0; ex=0; nx=0
for r in list(I.combinations(range(1,25),3))+[tuple(map(int,w.split(','))) for w in open(HERE+'/test_ratios.txt').read().split()]:
    a,b,d=r
    if gcd(a,b,d)>1 or any(x*a+y*b+z*d==0 for x,y,z in C): continue
    n+=1; f,p=analyse([x+d for x in(-d,-b,-a,0,a,b,d)]); need(not f,'common curve')
    z=[sum(c*a**i*b**j*d**l for i,j,l,c in q)==0 for q in pol]; ok=[all(any(z[i] for i in F_) for F_ in q) for q in pr]
    gen={point(o,r) for o in CU[:16]}; pred=gen|{point(o,r) for o,t in zip(CU[16:],ok) if t}
    real={(F(h)-2*d,F(y)) for h,y in p}; need(real<=pred,'place not predicted at '+str(r))
    x=len(real-gen); ex+=x; nx+=x>0; mx=max(mx,2*len(p))
need(ex>0,'no extra place met')
print(n,"ratios: most places",mx,"; places other than the 16 generic ones:",ex,"at",nx,"ratios, all predicted")
need(n==273 and ex==30,'counts'); print('CLOSED: test')
