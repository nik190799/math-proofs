# Reads centres.txt, the irrational algebraic points (x,y) at which blow_up.cpp changes its coordinates, checks the entries and writes residues.txt.
# Line of centres.txt:  x y t | f | r | g      x, y: approximations; t=0: theta=x and w=y, t=1: theta=y and w=x; f: irreducible polynomial with root theta (integer coefficients, highest first);
# r=(r0,r1,...): r0 w + r1 + r2 theta + r3 theta^2 = 0; g: polynomial with root w. The exact point is the one given by the root theta of f that is next to the approximation.
# Line of residues.txt: x y with 36 digits; degree n of f; log2 of a common denominator of x and y; a bound for the absolute values of their conjugates; 12 triples (p, x mod p, y mod p),
# where p is a prime near 2^61 at which f has a root, and x, y are taken modulo a prime ideal above p. First line: 12 primes for rational centres. They are chosen so that the cubic field
# of 729 X^3+243 X^2-1674 X+1, which contains all irrational centres that occur after a first change of coordinates at a rational one, has a root at them, too.
import sys,hashlib,os,mpmath as mp,sympy as sp
from math import gcd,log2
from sympy import ZZ
from sympy.polys.galoistools import gf_gcd,gf_pow_mod,gf_sub,gf_degree,gf_monic,gf_quo
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
mp.mp.dps=60; X=sp.symbols('X'); HERE=os.path.dirname(os.path.abspath(__file__))
def root(f,p):          # one root of f modulo p, or None
    f=gf_monic([c%p for c in f],p,ZZ)[1]
    g=f if gf_degree(f)==1 else gf_gcd(f,gf_sub(gf_pow_mod([1,0],p,f,p,ZZ),[1,0],p,ZZ),p,ZZ); a=1
    if gf_degree(g)<1: return None
    while gf_degree(g)>1:
        w=gf_gcd(g,gf_sub(gf_pow_mod([1,a],(p-1)//2,g,p,ZZ),[1],p,ZZ),p,ZZ); a+=1
        if 0<gf_degree(w)<gf_degree(g): g=w
    x=-gf_monic(g,p,ZZ)[1][1]%p; need(sum(c*pow(x,len(f)-1-i,p) for i,c in enumerate(f))%p==0,'root'); return x
P=[]; p=2**61-1
while len(P)<90: P.append(p); p=sp.prevprime(p)
def primes(f): R=[(p,a) for p in P for a in[root(f,p)] if a is not None][:12]; need(len(R)==12,'primes'); return R
S=open(HERE+'/centres.txt').read(); need(hashlib.sha256(S.encode()).hexdigest()=='5a1033f244c6677553615a0e60f9d5f3d141dc8f2d14433b4146467247c39928','centres.txt')
out=[' '.join(str(p) for p,_ in primes([729,243,-1674,1]))]; memo={}; deg={}
for l in S.splitlines():
    a,f,r,g=[z.split() for z in l.split('|')]; t=int(a[2]); near=[mp.mpf(z) for z in a[:2]]; f,r,g=(tuple(map(int,z)) for z in(f,r,g)); n=len(f)-1
    if f not in memo: F=sp.Poly(f,X); need(F.is_irreducible and n in(2,3) and F.content()==1,'polynomial'); memo[f]=(F,mp.polyroots(f,maxsteps=500,extraprec=300),primes(f))
    F,z,pr=memo[f]; k=[x for x in z if abs(x-near[t])<1e-15]; need(len(k)==1 and all(abs(x-k[0])>1e-9 for x in z if x is not k[0]) and abs(mp.im(k[0]))<1e-50,'approximation'); th=mp.re(k[0])
    need(len(r)==n+1 and r[0]!=0,'relation'); w=-sum(c*th**i for i,c in enumerate(r[1:]))/r[0]; need(abs(w-near[1-t])<1e-15,'approximation')
    W=sp.Poly([sp.Rational(-c,r[0]) for c in reversed(r[1:])],X,domain='QQ'); v=sp.Poly(0,X,domain='QQ')
    for c in g: v=(v*W+c).rem(sp.Poly(f,X,domain='QQ'))
    need(v.is_zero and g[0]!=0,'second coordinate'); q=abs(f[0]*g[0])//gcd(f[0],g[0]); gr=mp.polyroots(g,maxsteps=500,extraprec=300) if len(g)>2 else [mp.mpf(-g[1])/g[0]]; M=max(abs(x) for x in list(z)+list(gr))
    e=[]
    for p,x in pr: need(f[0]%p and r[0]%p,'prime'); y=-sum(c*pow(x,i,p) for i,c in enumerate(r[1:]))*pow(r[0],-1,p)%p; e.append('%d %d %d'%((p,y,x) if t else (p,x,y)))
    x,y=(w,th) if t else (th,w); out.append('%s %s %d %.6f %.6f '%(mp.nstr(x,36),mp.nstr(y,36),n,log2(q)+1e-6,float(M)+1e-6)+' '.join(e)); deg[n]=deg.get(n,0)+1
open('residues.txt','w').write('\n'.join(out)+'\n'); need(sum(deg.values())==507,'number of centres'); print('CLOSED: centres by degree',deg)
