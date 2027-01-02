# Second check of the gluing steps (no code shared with charts.py and k5.py).
# usage: glue.py k LIST     k = 5 or 6, LIST = 5-free triples of concentric regular k-gons, one per line: radius angle radius angle radius angle
#  1. every set of four k-gons that contains two listed triples with a common pair is looked at (positions equal within TOL).
#     k = 5: it has a 5-set with all squared distances apart by > .004 (largest radius 1).
#     k = 6: the same with .006, except for one set: 1, 1 at 30 degrees, .5176 at +-15 degrees (the two 12-gons).
#  2. k = 5: a listed triple with one ring doubled, x -> x(1+e), 0<|e|<=.03: to first order in e there is a 5-set whose distances are apart at e=0 or split linearly in e.
import sys,cmath,math,itertools
k=int(sys.argv[1]); TOL,GAP=((4e-3,.004) if k==5 else (3e-3,.006)); M=360/k; W=[cmath.exp(2j*math.pi*i/k) for i in range(k)]; NP=4*k
S=[]
for l in open(sys.argv[2]):
    v=list(map(float,l.split())); z=[cmath.rect(v[i],v[i+1]) for i in (0,2,4)]; S+=[z,[u.conjugate() for u in z]]
key=lambda z:(abs(z),(math.degrees(cmath.phase(z))+1e-4)%M)                     # a k-gon = radius and angle
def same(a,b,t): x=abs(a[1]-b[1])%M; return abs(a[0]-b[0])<t and min(x,M-x)*a[0]<60*t
def rainbow(P,sep):   # depth first over 5-sets, first point in the first place of its k-gon
    n=len(P)
    def go(c,d,s):
        if len(c)==5: return c
        for a in range(s,n):
            if not c and a%k: continue
            e=[(b,a) for b in c]
            if all(sep(x,y) for i,x in enumerate(e) for y in d+e[:i]):
                r=go(c+[a],d+e,a+1)
                if r: return r
        return None
    return go([],[],0)
def twelve(R):        # the four rings of the two 12-gons of radii 1 and 2 sin 15 degrees
    R=sorted(R,key=abs); r=abs(R[3]); f=6/math.pi*1j; a=[cmath.log((z/R[3])**6) for z in R]
    return all(abs(abs(z)/r-v)<2e-3 for z,v in zip(R,(.5176381,.5176381,1,1))) and sorted(round(x.imag/math.pi*2)%4 for x in a) in ([0,1,2,3],) and all(abs(x.imag/math.pi*2-round(x.imag/math.pi*2))<.05 for x in a)
four=bad=near=spec=0
for A in S:
    for i,j,l in ((0,1,2),(0,2,1),(1,2,0)):
        for B in S:
            for p,q,r in itertools.permutations(range(3)):
                if abs(abs(B[q]/B[p])-abs(A[j]/A[i]))>TOL*max(1,abs(A[j]/A[i])): continue
                f=A[i]/B[p]; u,v=key(A[j]),key(B[q]*f)
                if not same(u,v,TOL*max(abs(A[i]),abs(A[j]))): continue
                x=B[r]*f; R=[A[i],A[j],A[l],x]; m=max(map(abs,R))
                if same(key(x),key(A[l]),4e-3*m): near+=1; continue              # the same triple again
                four+=1; P=[z/m*w for z in R for w in W]; d2={(a,b):abs(P[a]-P[b])**2 for a in range(NP) for b in range(a+1,NP)}
                if not rainbow(P,lambda x,y:abs(d2[x]-d2[y])>GAP):
                    if k==6 and twelve(R): spec+=1
                    else: bad+=1; print("   no 5-set found:",R)
dbl=0
if k==5:
    for z in S:
        m=max(map(abs,z))
        for i in range(3):
            R=[u/m for u in z]+[z[i]/m]; P=[u*w for u in R for w in W]; V=[u*w*(j==3) for j,u in enumerate(R) for w in W]
            d0={};d1={}
            for a in range(20):
                for b in range(a+1,20): h,g=P[a]-P[b],V[a]-V[b]; d0[a,b]=abs(h)**2; d1[a,b]=2*(h*g.conjugate()).real
            # second order terms: |g|^2 e^2 <= 4 R^2 e^2, so a difference of two of them is <= 4*.03*|e|*R^2 = .12 R^2 |e|
            r2=abs(R[3])**2; sep=lambda x,y:abs(d0[x]-d0[y])>.03*(abs(d1[x]-d1[y])+.12*r2)+1e-3 or abs(d0[x]-d0[y])<1e-6 and abs(d1[x]-d1[y])>.12*r2+1e-3
            # a zero of d0[x]-d0[y] must be structural: the same pair of places after identifying ring 3 with ring i
            def typ(x): a,b=((i*5+c%5) if c>=15 else c for c in x); q=a//5,b//5; t=(b-a)%5; return (q,t if q[0]!=q[1] else min(t,5-t)) if q[0]<=q[1] else ((q[1],q[0]),(-t)%5)
            c=rainbow(P,lambda x,y:sep(x,y) and (abs(d0[x]-d0[y])>1e-3 or typ(x)==typ(y))); dbl+=1
            if not c: bad+=1; print("   doubled ring: nothing found",i,R)
ok=bad==0 and four>0 and (k==5 or spec>0)
print(f"glue k={k}: {len(S)} triples with mirror images, {four} gluings, {near} trivial, {dbl} doubled rings, equal to the two 12-gons {spec}, other sets of four rings without a 5-set {bad}:","OK" if ok else "FAILED"); sys.exit(not ok)
