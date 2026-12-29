# Lemma 11: S has no good five and 8 or more points on the line y=0. Bounds |S|. Exact arithmetic (integers, fractions, integer polynomials).
# Input: output of  line 8.  A point off the line lies, for EVERY good four R on the line, on a bisector of R or a circle (centre r in R, radius a distance in R).
import sys, hashlib, itertools as I
from fractions import Fraction as F
from math import gcd,isqrt
from collections import defaultdict
def rb(R):
    d=[R[j]-R[i] for i in range(4) for j in range(i+1,4)]; return len(set(d))==6
def analyse(P):
    P=[2*x for x in P]  # midpoints integral
    Rs=[]
    for R in I.combinations(P,4):
        if rb(R):
            m=frozenset((a+b)//2 for a,b in I.combinations(R,2))
            ds=[b-a for a,b in I.combinations(R,2)]
            Rs.append((m,frozenset((r,d) for r in R for d in ds)))
    if not Rs: return None
    full=[];pts=set()
    Rs=[(m,c,{r for r,_ in c},{d*d for _,d in c}) for m,c in Rs]; R1=min(Rs,key=lambda z:len(z[0])+len(z[1]))
    seen={}
    def ok(h,y2): # y2>0
        if (h,y2) not in seen: seen[h,y2]=test(h,y2)
        return seen[h,y2]
    def test(h,y2):
        v={r:(h-r)**2+y2 for r in P}      # squared distances to the points on the line
        return all(h in m or any(v[r] in S for r in rs) for m,_,rs,S in Rs)
    for h in R1[0]:
        rest=[z for z in Rs if h not in z[0]]
        if not rest: full.append(('L',h)); continue
        for r,d in rest[0][1]:
            y2=d*d-(h-r)**2
            if y2>0 and ok(h,y2): pts.add((F(h),F(y2)))
    for r,d in R1[1]:
        rest=[z for z in Rs if (r,d) not in z[1]]
        if not rest: full.append(('C',r,d)); continue
        for h in rest[0][0]:
            y2=d*d-(h-r)**2
            if y2>0 and ok(h,y2): pts.add((F(h),F(y2)))
        for q,e in rest[0][1]:
            if q!=r:
                h=F(d*d-e*e+q*q-r*r,2*(q-r)); y2=d*d-(h-r)**2
                if y2>0 and ok(h,y2): pts.add((h,y2))
    return full,pts
def cr(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def parse(l):
    v=tuple(map(int,l.split(':')[0].split()[3:6])); pts=[tuple(map(int,x.strip('()').split(','))) for x in l.split(':')[1].split()]
    return v,pts
def param(v,pts):
    im=[cr(p,v) for p in pts]
    # coordinates in basis e1=im1-im0,e2 = first independent ; rational
    b0=im[0]; D=[tuple(x-y for x,y in zip(p,b0)) for p in im]
    e1=D[1]
    e2=next(d for d in D if any(cr(e1,d)))
    n=cr(e1,e2); k=next(i for i in range(3) if n[i])
    out=[]
    for d in D:
        a=F(cr(d,e2)[k],n[k]); b=F(cr(e1,d)[k],n[k]); out.append((a,b))
    L=1
    for a,b in out: L=L*(a.denominator*b.denominator)//gcd(L,a.denominator*b.denominator)
    return [(int(2*L*a),int(2*L*b)) for a,b in out]   # point = a + b tau, even
def norm(d):
    return d if d>(0,0) else (-d[0],-d[1])
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def sub(p,q):
    n=max(len(p),len(q)); return [ (p[i] if i<len(p) else 0)-(q[i] if i<len(q) else 0) for i in range(n)]
def prim(p):
    p=list(p)
    while p and p[-1]==0: p.pop()
    g=0
    for x in p: g=gcd(g,x)
    if p and p[-1]<0: g=-g
    return tuple(x//g for x in p)
def ev(p,r):
    v=F(0)
    for c in reversed(p): v=v*r+c
    return v
def divs(n):
    n=abs(n); return [d for d in range(1,isqrt(n)+1) if n%d==0]+[n//d for d in range(1,isqrt(n)+1) if n%d==0]
cache={}
TS=[F(1009+17*i,1013+31*i*i) for i in range(9)]
def factors(p):
    p=prim(p)
    if p in cache: return cache[p]
    q=list(p); out=set()
    while q and q[0]==0 : q=q[1:]; out.add((0,1))
    while len(q)>=3:
        r0=None
        if len(q)==3:
            D=q[1]*q[1]-4*q[2]*q[0]
            if D<0: break
            s=isqrt(D)
            if s*s==D: r0=F(-q[1]+s,2*q[2])
        else:
            for b in set(divs(q[-1])):
                for a in set(divs(q[0])):
                    for e in(a,-a):
                        if q[0]*b**3+q[1]*e*b*b+q[2]*e*e*b+q[3]*e**3==0: r0=F(e,b);break
                    if r0 is not None:break
                if r0 is not None:break
        if r0 is None: break
        out.add(prim([-r0.numerator,r0.denominator]))
        n=len(q)-1; nq=[F(0)]*n; nq[n-1]=F(q[n])
        for i in range(n-1,0,-1): nq[i-1]=q[i]+r0*nq[i]
        L=1
        for x in nq: L=L*x.denominator//gcd(L,x.denominator)
        q=list(prim([int(x*L) for x in nq]))
    if len(q)>=2 and not(len(q)==3 and q[1]*q[1]-4*q[2]*q[0]<0): out.add(prim(q))
    cache[p]=out; return out
def pw(c): return sub(mul(c[1],c[1]),mul(c[2],c[2]))
def poly(c1,c2,c3):
    cs=[c for c in(c1,c2,c3) if c[0]=='C']; ls=[c for c in(c1,c2,c3) if c[0]=='L']
    if len(ls)>=2: return None      # two different parallel lines never meet (tau not degenerate) unless equal midpoints: handled below
    if ls:
        a,b=cs
        return sub(sub(pw(a),pw(b)),mul([2*x for x in ls[0][1]],sub(a[1],b[1])))
    a,b,c=cs
    return sub(mul(sub(b[1],a[1]),sub(pw(c),pw(a))),mul(sub(c[1],a[1]),sub(pw(b),pw(a))))
def family(P,extra=4):
    # P: points a+b*tau as pairs (a,b). Result: the special sets of integers (ratios at which two distances coincide); the number of curves common to all good fours;
    # the number of places (up to reflection) at every ratio; the irreducible polynomial f with the most further places at its roots, and that number; all these numbers
    # for the f of degree > 1; the largest exact number of places at a rational ratio without coincidences.
    m=len(P); dif={(i,j):norm((P[j][0]-P[i][0],P[j][1]-P[i][1])) for i in range(m) for j in range(i+1,m)}
    ds=sorted(set(dif.values())); deg=set()
    for a,b in I.combinations(ds,2):
        for s in(1,-1):
            x=(a[0]-s*b[0],a[1]-s*b[1])
            if x[1]: deg.add(F(-x[0],x[1]))
    for a in ds:
        if a[1]: deg.add(F(-a[0],a[1]))
    # equal midpoints r_i+r_j=r_k+r_l is an equality of distances, so also in deg
    zs=set()
    for t in deg:
        w=[a+b*t for a,b in P]
        if len(set(w))<m: continue
        L=1
        for x in w:L=L*x.denominator//gcd(L,x.denominator)
        w=sorted(int(x*L) for x in w); g=0
        for x in w:g=gcd(g,x-w[0])
        a=tuple((x-w[0])//g for x in w); b=tuple((w[-1]-x)//g for x in reversed(w)); zs.add(min(a,b))
    Rs=[]
    for R in I.combinations(range(m),4):
        d=[dif[i,j] for i,j in I.combinations(R,2)]
        if len(set(d))==6:
            c=set(('L',((P[i][0]+P[j][0])//2,(P[i][1]+P[j][1])//2)) for i,j in I.combinations(R,2)); c|=set(('C',P[i],e) for i in R for e in d); Rs.append(c)
    Rs.sort(key=len); full=[c for c in Rs[0] if all(c in R for R in Rs)]; pairs=set()
    for c in Rs[0]:
        for R in Rs:
            if c not in R:
                for d in R:
                    if c[0]=='L'==d[0] or (c[0]=='C'==d[0] and c[1]==d[1]): continue
                    pairs.add((c,d) if c<d else (d,c))
                break
    gen=0; genp=set(); cnt=defaultdict(int); dg=set(prim([-t.numerator,t.denominator]) for t in deg)
    for c1,c2 in pairs:
        rest=[R for R in Rs if c1 not in R and c2 not in R]; cur=None; used=0
        for R in rest:
            fs=set(); zero=False
            for c3 in R:
                if c3[0]=='C' and ((c1[0]=='C' and c1[1]==c3[1]) or (c2[0]=='C' and c2[1]==c3[1])): continue # concentric, different radius
                p=poly(c1,c2,c3)
                if p is None: continue
                if not any(p): zero=True;break
                fs|=factors(p)
            if zero: continue
            fs-=dg; fs={f for f in fs if len(f)>1}
            cur=fs if cur is None else cur&fs; used+=1
            if not cur or used>=extra: break
        if cur is None:
            # identify the point as a function of tau: h has degree (2,1), y^2 degree (4,2) at most, so 9 exact values decide equality
            sig=[]
            for t in TS:
                a,b=(c1,c2) if c1[0]=='C' else (c2,c1)
                r=a[1][0]+a[1][1]*t; d2=(a[2][0]+a[2][1]*t)**2
                if b[0]=='L': h=b[1][0]+b[1][1]*t
                else:
                    q=b[1][0]+b[1][1]*t; e2=(b[2][0]+b[2][1]*t)**2; h=(d2-e2+q*q-r*r)/(2*(q-r))
                sig.append((h,d2-(h-r)**2))
            if all(z[1]==0 for z in sig): continue   # on the axis
            genp.add(tuple(sig))
        else:
            for f in cur: cnt[f]+=1
    big=0
    for f in list(cnt):
        if len(f)==2:      # rational tau: count exactly with off.analyse
            t=F(-f[0],f[1]); w=[a+b*t for a,b in P]; L=1
            for x in w:L=L*x.denominator//gcd(L,x.denominator)
            w=sorted(int(x*L) for x in w); fu,pt=analyse(w); big=max(big,len(pt)); del cnt[f]
            if len(fu)>len(full): sys.exit("NOT CLOSED: extra common curve")
    gen=len(genp)
    b=max(cnt.items(),key=lambda z:z[1]) if cnt else (None,0)
    return zs,len(full),gen,b,dict(cnt),2*big

if __name__=="__main__":
    if hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest()!='0079d0f1792daf301d4dda9545dc3187fabb2494b5b1893a41ea63f1aa650738': sys.exit("REFUSED: not the output of  line 8")
    ints=[];fams=[];sizes={}
    for l in open(sys.argv[1]):
        if l[0]=='Z': ints.append(list(map(int,l.split()[1:])))
        elif l[0]=='G': fams.append(l)
        elif l[0]=='m': sizes[int(l.split()[0][2:])]=l
    ints=[P for P in ints if len(P)>=8]; fams=[l for l in fams if l.count('(')>=8]
    c={m:sum(len(P)==m for P in ints) for m in range(8,13)}
    print("integer sets",c,"one-parameter types",len(fams))
    if c!={8:198,9:55,10:9,11:1,12:0} or len(fams)!=29 or max(sizes)!=11 or any(not l.startswith('G mode1') or l.count('(')!=8 for l in fams): sys.exit("REFUSED: list of line types incomplete")
    worst=0; seen=set(tuple(P) for P in ints)
    def total(P):
        full,pts=analyse(P); C=[x for x in full if x[0]=='C']; L=[x for x in full if x[0]=='L']
        if C: sys.exit("NOT CLOSED: common circle")
        return len(P)+2*len(pts)+11*len(L)
    for P in ints: worst=max(worst,total(P))
    print("integer sets: at most",worst,"points in all"); wf=0
    for l in fams:
        P=param(*parse(l)); zs,full,gen,b,_,q=family(P)
        if full: sys.exit("NOT CLOSED: common curve")
        wf=max(wf,8+q,8+2*(gen+b[1]))
        for z in zs: worst=max(worst,total(list(z)))
    print("one-parameter types: at most",wf,"points in all; with their special members",max(wf,worst))
    if max(worst,wf)>111: sys.exit("NOT CLOSED")
    print("CLOSED: 8 or more points on a line leave at most 111 points in all")
