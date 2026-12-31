# Counts every quantity of Lemmas R1 to R4 exactly on real sets (points of a quadratic lattice with integer coordinates; regular polygons with centre by index arithmetic).   usage: test_circles.py ./rec
import sys
from collections import defaultdict
from math import gcd
import formula as check; VS=('theorem','conditional')
def lattice(name,pts,form):   # |(x,y)|^2 = x^2+form*xy+y^2
    pts=list(pts); N=len(pts); ang=None
    d2=lambda p,q:(p[0]-q[0])**2+form*(p[0]-q[0])*(p[1]-q[1])+(p[1]-q[1])**2
    import math
    s=math.sqrt(3)/2 if form else 1
    xy=[(p[0]+(.5*p[1] if form else 0),s*p[1]) for p in pts]
    circ=[]
    for a in range(N):
        D=defaultdict(list)
        for b in range(N):
            if b!=a: D[d2(pts[a],pts[b])].append(b)
        for L in D.values():
            L.sort(key=lambda b:math.atan2(xy[b][1]-xy[a][1],xy[b][0]-xy[a][0])); circ.append((a,L))
    def line(b,c):            # bisector: 2<x,c-b> = |c|^2-|b|^2 in the form; normalised
        u,v=pts[b],pts[c]; f=lambda p:p[0]**2+form*p[0]*p[1]+p[1]**2
        dx,dy=v[0]-u[0],v[1]-u[1]; A,B,C=2*dx+form*dy,2*dy+form*dx,f(v)-f(u)
        g=gcd(gcd(A,B),C) or 1; A,B,C=A//g,B//g,C//g
        return (A,B,C) if (A,B)>(0,0) else (-A,-B,-C)
    return name,N,circ,line
def polygon(m):
    P=range(m+1); circ=[]     # m = centre
    circ.append((m,list(range(m))))
    for a in range(m):
        D=defaultdict(list)
        for b in range(m):
            if b!=a: D[min((a-b)%m,(b-a)%m)].append(b)
        circ+= [(a,L) for L in D.values()]+[(a,[m])]
    # radius = side distance coincides only for m=6 (merged there wrongly, so avoid m=6)
    def line(b,c): return ('p',(b+c)%m) if m not in (b,c) else ('r',b,c)
    return '%d-gon+centre'%m,m+1,circ,line
CNT=[0,0]
def run(name,N,circ,line):
    S=sum(len(L) for a,L in circ); assert S==N*(N-1)
    T=sum(len(L)*(len(L)-1)//2 for a,L in circ); top=max(len(L) for a,L in circ)
    X=lambda J:sum(max(0,len(L)-J) for a,L in circ)
    for J0 in (3,5,8): assert sum(len(L)**2 for a,L in circ)<=J0*S+(J0+1)*X(J0)+2*sum(X(J) for J in range(J0+1,top+1))
    out=[]
    for J in (3,4,6,8,12):
        G=[(a,L) for a,L in circ if len(L)>=J]
        if not G: continue
        mult=defaultdict(int); t=defaultdict(int)
        for a,L in G:
            t[a]+=1
            for i in range(len(L)): mult[frozenset((L[i],L[(i+1)%len(L)]))]+=1
        for k in (1.5,2,3,5):
            lam=sum(max(0,m-k) for m in mult.values())
            on=defaultdict(set)
            byl=defaultdict(list)
            for a,L in G:
                for i in range(len(L)): byl[line(L[i],L[(i+1)%len(L)])].append(a)
            rhs=0
            for l,As in byl.items():
                ts=sorted((t[a] for a in set(As)),reverse=True)     # only centres that have an arc on l: a smaller right side than in the lemma
                for u in range(1,(ts[0] if ts else 0)+1): rhs+=2*max(0,sum(1 for x in ts if x>=u)-k)
            assert lam<=rhs+1e-9,(name,J,k,lam,rhs)
            for v in VS:
                check.setup(v); a=2*float(check.A)/27; B=float(check.B)
                assert lam<=2*(a*N/(k-1)**2+B)*len(G)+1e-9
                x=check.X_rich(N,J); CNT[x is not None]+=1; assert x is None or X(J)<=x
            out.append((J,k,len(G),int(lam),int(rhs)))
    for v in VS:
        check.setup(v); tm=check.T_rich(N); assert tm is None or T<=tm,(T,tm); print(name,v,'N',N,'T/N^2 %.2f'%(T/N/N),'bound/N^2',None if tm is None else '%.1f'%(tm/N/N))
    print('   (J,k,circles,excess,layer bound):',[o for o in out if o[3]>0][:6])
for n in (6,10,16,22): run(*lattice('grid%d'%n,[(x,y) for x in range(n) for y in range(n)],0))
for r in (7,16,31,75): run(*lattice('hexdisc%d'%r,[(x,y) for x in range(-9,10) for y in range(-9,10) if x*x+x*y+y*y<=r],1))
run(*lattice('strip',[(x,y) for x in range(40) for y in range(4)],0))
for m in (11,30,41,120): run(*polygon(m))

print('Lemma R2 applicable / not:',CNT[1],CNT[0])
print('CLOSED: Lemmas R1 to R4 on the sets' if CNT[1]>=100 else 'NOT CLOSED: too few cases'); sys.exit(CNT[1]<100)
