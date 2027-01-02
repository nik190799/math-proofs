# Second program for Lemma 11 (own exact count). Input: l5.txt from line2.py 5 l5.txt ; argument: output of line 8, for comparison of the lists.
import itertools as I, sys, ast
from fractions import Fraction as F
from math import gcd
from functools import reduce
import sympy as sp
def rb(R):
    d=[abs(a-b) for a,b in I.combinations(R,2)]; return len(set(d))==len(d) and 0 not in d
def intset(P):   # returns (#common lines, #common circles, #points upper half not on common curves)
    P=[2*x for x in P]; cs=[]
    for R in I.combinations(P,4):
        if rb(R):
            c={('L',(a+b)//2) for a,b in I.combinations(R,2)}|{('C',r,abs(a-b)) for r in R for a,b in I.combinations(R,2)}; cs.append(c)
    com=set.intersection(*cs)
    # any admissible point off common curves lies on curve c1 of cs[0] and on a curve of the first R missing c1
    X=set()
    for c1 in cs[0]-com:
        R=next(c for c in cs if c1 not in c)
        for c2 in R:
            a,b=(c1,c2) if c1[0]=='C' else (c2,c1)
            if a[0]=='L': continue
            if b[0]=='L': h=F(b[1])
            elif a[1]==b[1]: continue
            else: h=F(a[2]**2-b[2]**2-a[1]**2+b[1]**2,2*(b[1]-a[1]))
            y=a[2]**2-(h-a[1])**2
            if y>0: X.add((h,y))
    on=lambda c,h,y:h==c[1] if c[0]=='L' else (h-c[1])**2+y==c[2]**2
    X=[p for p in X if all(any(on(c,*p) for c in R) for R in cs) and not any(on(c,*p) for c in com)]
    return sum(c[0]=='L' for c in com),sum(c[0]=='C' for c in com),len(X)
def N_bound(n,t): return max(n+11*t[0]+22*t[1]+2*t[2], 0)
Zs=[tuple(map(int,l.split()[2:])) for l in open('l5.txt') if l[0]=='Z']
from collections import defaultdict
best=defaultdict(list)
for z in Zs:
    if len(z)>=8: t=intset(z); best[len(z)].append((N_bound(len(z),t),t,z))
for m in best: print("size",m,"sets",len(best[m]),"worst",sorted(best[m],reverse=True)[:3],flush=True)
# one-parameter families
x=sp.symbols('x')
def pm(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,p in enumerate(a):
        for j,q in enumerate(b): r[i+j]+=p*q
    return r
def pl(a,b,s=1):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(n)]
memo={}
def fac(p):
    p=list(p)
    while p and p[-1]==0:p.pop()
    if not p: return None
    g=reduce(gcd,p); p=tuple(q//g for q in p)
    if p[-1]<0:p=tuple(-q for q in p)
    if p not in memo:
        memo[p]=frozenset(tuple(int(c) for c in reversed(sp.Poly(f,x).all_coeffs())) for f,_ in sp.factor_list(sp.Poly(list(reversed(p)),x))[1]) if len(p)>1 else frozenset()
    return memo[p]
def row(c):  # curve: A*w + B*h + C = 0 , w=h^2+y^2
    if c[0]=='L': return ([0],[1],[-q for q in c[1]])
    return ([1],[-2*q for q in c[1]],pl(pm(c[1],c[1]),pm(c[2],c[2]),-1))
def cof(r,s):
    f=lambda i,j:pl(pm(r[i],s[j]),pm(r[j],s[i]),-1)
    return f(1,2),f(2,0),f(0,1)
def det(k,t): return pl(pl(pm(k[0],t[0]),pm(k[1],t[1])),pm(k[2],t[2]))
def fam(pts):
    # point = a+b*t affine coordinates. choose p0 origin, p1 unit direction
    v=[(2*(p[0]-pts[0][0]),2*(p[1]-pts[0][1])) for p in pts]; n=len(v)
    e=v[1]; f=next(w for w in v if e[0]*w[1]-e[1]*w[0]); D=e[0]*f[1]-e[1]*f[0]
    P=[(2*(w[0]*f[1]-w[1]*f[0]),2*(e[0]*w[1]-e[1]*w[0])) for w in v]; g=reduce(gcd,[c for p in P for c in p])
    P=[(2*a//g,2*b//g) for a,b in P]       # even; value a+b t ; t=infinity makes p0=p1
    df=lambda i,j:max((P[i][0]-P[j][0],P[i][1]-P[j][1]),(P[j][0]-P[i][0],P[j][1]-P[i][1]))
    ds={df(i,j) for i,j in I.combinations(range(n),2)}; deg=set()
    for a in ds:
        if a[1]: deg.add(F(-a[0],a[1]))
        for b in ds:
            for s in(1,-1):
                if a!=b and a[1]-s*b[1]: deg.add(F(-(a[0]-s*b[0]),a[1]-s*b[1]))
    worst=(0,)
    for t in deg:
        w=[a+b*t for a,b in P]
        if len(set(w))<n: continue
        L=reduce(lambda p,q:p*q//gcd(p,q),[q.denominator for q in w]); w=[int(q*L) for q in w]; g=reduce(gcd,[q-w[0] for q in w]); w=[(q-w[0])//g for q in w]
        r=intset(w); worst=max(worst,(N_bound(n,r),r,sorted(w)))
    cs=[]
    for R in I.combinations(range(n),4):
        d=[df(i,j) for i,j in I.combinations(R,2)]
        if len(set(d))==6: cs.append({('L',((P[i][0]+P[j][0])//2,(P[i][1]+P[j][1])//2)) for i,j in I.combinations(R,2)}|{('C',P[i],q) for i in R for q in d})
    com=set.intersection(*cs)
    bad={fk for t in deg for fk in fac((-t.numerator,t.denominator))}
    pairs=set()
    for c1 in cs[0]-com:
        R=next(c for c in cs if c1 not in c)
        for c2 in R:
            if c1[0]==c2[0] and (c1[0]=='L' or c1[1]==c2[1]): continue
            pairs.add(frozenset((c1,c2)))
    gen=set(); cnt=defaultdict(set); TS=[F(1009+17*i,1013+31*i*i) for i in range(9)]
    ev=lambda p,t:sum(c*t**i for i,c in enumerate(p))
    for q in pairs:
        c1,c2=q; k=cof(row(c1),row(c2)); cur=None; used=0
        # curve A w + B h + C=0: (w:h:1) = k ; identify as function of t (cross-multiplied degree <=4, 9 values decide)
        sig=tuple(sorted([]))
        vals=[tuple(ev(z,t) for z in k) for t in TS]; assert all(z[2] for z in vals)
        sig=tuple((z[0]/z[2],z[1]/z[2]) for z in vals)
        if all(w==h*h for w,h in sig): continue   # on the axis for every t
        for R in cs:
            if c1 in R or c2 in R: continue
            s=set(); always=False
            for c3 in R:
                if any(c3[0]==c[0] and (c[0]=='L' or c[1]==c3[1]) for c in (c1,c2)): continue
                fa=fac(det(k,row(c3)))
                if fa is None: always=True;break
                s|=fa
            if always: continue
            s-=bad; cur=s if cur is None else cur&s; used+=1
            if not cur or used>=5: break
        if cur is None: gen.add(sig)
        else:
            for f in cur:cnt[f].add(sig)
    gen_=len(gen); mx=max((len(v-gen) for v in cnt.values()),default=0); gen=gen_
    return len(com),gen,mx,(n+2*(gen+mx)) if not com else None,worst
if __name__=="__main__":
    fams=[ast.literal_eval(l.split(None,2)[2]) for l in open('l5.txt') if l[0]=='G' and l.split()[1]=='8']
    out=[]
    for p in fams: r=fam(p); out.append(r); print(r,flush=True)
    if any(r[3] is None for r in out): sys.exit("NOT CLOSED: common curve")
    print("families",len(out),"max N nondegenerate (distinct points)",max(r[3] for r in out),"degenerate worst",max(r[4] for r in out))
    top=max([v[0] for b in best.values() for v in b]+[r[3] for r in out]+[r[4][0] for r in out])
    mine={z for z in Zs if len(z)>=8}; other={tuple(map(int,l.split()[1:])) for l in open(sys.argv[1]) if l[0]=='Z'}
    if len(fams)!=29 or {m:len(best[m]) for m in best}!={8:198,9:55,10:9,11:1} or mine!=other: sys.exit("NOT CLOSED: lists of line types differ")
    print("the two lists of line types agree; at most",top,"points in all"); 
    if top>111: sys.exit("NOT CLOSED")
    print("CLOSED (second program): 8 or more points on a line leave at most 111 points in all")
