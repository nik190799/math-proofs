# Types with two free ratios: P = linear forms in a,b,d, at every ratio a:b:d at which no two distances of the type coincide. usage: two_ratios.py N   (N=0,1,2,3; writes two_N.txt)
# A place above the line lies on a curve of a good four R1 and on a curve of another good four. GENERIC places exist for every ratio. A CONDITIONAL item is a pair of curves whose intersection is
# a place only if in every one of some conditions (one for each good four) one of the listed polynomials vanishes.
# The generic places are put into classes of at most four. Two places p,q of a class are incompatible (P+p+q and P+p+q' both contain a good five) unless in every one of up to four conditions (one for
# each triple T of P) one of the listed polynomials vanishes; such a pair of places is an item, too. So the number of points of S above the line is at most (classes) + (items whose conditions hold).
# Hence |S| <= 6 + (capacity of the common curves) + 2*(classes + items), and it is enough that at most GOAL items hold.
import sys,hashlib,itertools as I,sympy as sp
from collections import Counter
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
need(hashlib.sha256(open('six_two.txt','rb').read()).hexdigest()=='94e3ee2b3f2c2452e1ba8232b589038cecb13c444fa9d3d13bb0a29abdaedaee','six_two.txt')
n=int(sys.argv[1]); CL,NT,MX=4,4,4      # places in a class, conditions of a pair, largest degree of a polynomial
row=[list(map(int,l.split())) for l in open('six_two.txt')][n]; pts=[tuple(row[3*i:3*i+3]) for i in range(6)]
ring,a,b,d=sp.ring('a,b,d',sp.ZZ); P=[2*(x*a+y*b+z*d) for x,y,z in pts]
nm=lambda p:p if p.LC>0 else -p
key=lambda c:(c[0],)+tuple(str(x) for x in c[1:])
Rs=[]
for R in I.combinations(P,4):
    ds=[nm(x-y) for x,y in I.combinations(R,2)]
    if len(set(ds))==6: Rs.append(set(('L',(x+y).quo_ground(2)) for x,y in I.combinations(R,2))|set(('C',r,e) for r in R for e in ds))
Rs.sort(key=len)
best=None
for R1 in Rs:
    c0=sum(min([len(R) for R in Rs if c not in R],default=1000) for c in R1)
    if best is None or c0<best[0]: best=(c0,R1)
pairs=set(); full=[]
for c in sorted(best[1],key=key):
    z=[R for R in Rs if c not in R]
    if not z: full.append(c); continue
    for e in min(z,key=len):
        if c[0]=='L'==e[0] or (c[0]=='C'==e[0] and c[1]==e[1]): continue      # parallel lines / concentric circles: different, no common point
        pairs.add(tuple(sorted((c,e),key=key)))
pw=lambda c:c[1]**2-c[2]**2
def poly(c1,c2,c3):                    # vanishes if the three curves have a common point off l (centres/lines perpendicular to l)
    cs=[c for c in(c1,c2,c3) if c[0]=='C']; ls=[c for c in(c1,c2,c3) if c[0]=='L']
    if len(ls)>=2: return None
    if ls: return pw(cs[0])-pw(cs[1])-2*ls[0][1]*(cs[0][1]-cs[1][1])
    x,y,w=cs; return (y[1]-x[1])*(pw(w)-pw(x))-(w[1]-x[1])*(pw(y)-pw(x))
cache={}
def fac(p):
    p=nm(p.primitive()[1])
    if p not in cache: cache[p]=[nm(g) for g,_ in p.factor_list()[1]]
    return cache[p]
ds=set(nm(x-y) for x,y in I.combinations(P,2)); deg=set(nm(x.primitive()[1]) for x in ds)|{nm(q.primitive()[1]) for x,y in I.combinations(ds,2) for q in(x-y,x+y)}
gen=[];items=[]
for o in sorted(pairs,key=lambda o:(key(o[0]),key(o[1]))):
    c1,c2=o; conds=[]
    for R in Rs:
        if c1 in R or c2 in R: continue
        fs=set();zero=False
        for c3 in R:
            if c3[0]=='C' and any(c[0]=='C' and c[1]==c3[1] for c in o): continue
            p=poly(c1,c2,c3)
            if p is None: continue
            if p==0: zero=True;break
            fs|=set(fac(p))
        if not zero: conds.append(frozenset(fs-deg))
    if not conds: gen.append(o)
    elif all(conds): items.append(conds)
ncond=len(items)
one=ring(1)
def place(c1,c2):                      # x=X/W, y^2=H/W^2, |p-Pj|^2=DD[j]/W
    if c1[0]=='L': c1,c2=c2,c1
    X,W=(c2[1],one) if c2[0]=='L' else (pw(c2)-pw(c1),2*(c2[1]-c1[1]))
    g=X.gcd(W); X=X.quo(g); W=W.quo(g)
    q=c1[1]; e=c1[2]**2; u=X-q*W
    return X,W,W**2*e-u**2,[W*(e+p*p-q*q)-2*X*(p-q) for p in P]
Q=[]
for o in gen:
    p=place(*o)
    if not any(p[0]*q[1]==q[0]*p[1] and p[3][0]*q[1]==q[3][0]*p[1] for q in Q): Q.append(p)
N=len(Q); caps=sum(6 if c[0]=='L' else 20 for c in full)
T3=[t for t in I.combinations(range(6),3) if len({nm(P[i]-P[j]) for i,j in I.combinations(t,2)})==3]
D2={(i,j):(P[i]-P[j])**2 for i in range(6) for j in range(6)}
def solo(p,t):
    r=[p[3][i]-D2[j,k]*p[1] for i in t for j,k in I.combinations(t,2)]+[p[3][i]-p[3][j] for i,j in I.combinations(t,2)]
    return None if any(x==0 for x in r) else r
S=[{t:solo(p,t) for t in T3} for p in Q]
def edge(i,j):
    p,q=Q[i],Q[j]; W1,W2=p[1],q[1]; u=p[0]*W2-q[0]*W1; A=W1**2;B=W2**2; base=u*u+p[2]*B+q[2]*A; Z=4*p[2]*q[2]*A*B; mem={}
    def g(k):
        if k not in mem:
            M=base-(D2[k[1]]*A*B if k[0]==0 else p[3][k[1]]*W1*B if k[0]==1 else q[3][k[1]]*W2*A); mem[k]=M*M-Z
        return mem[k]
    good=[]
    for t in T3:
        if S[i][t] is None or S[j][t] is None: continue
        r=[p[3][x]*W2-q[3][y]*W1 for x in t for y in t]
        if any(x==0 for x in r): continue
        r+=[g((0,z)) for z in I.combinations(t,2)]+[g((s,x)) for s in(1,2) for x in t]
        if any(x==0 for x in r): continue
        good.append(S[i][t]+S[j][t]+r)
    if not good: return None
    good.sort(key=lambda r:sum(sum(x.LM) for x in r)); res=[]
    for r in good:
        if len(res)==NT: break
        if any(sum(x.LM)>16 for x in r): continue
        F=frozenset(g for x in r for g in fac(x))-deg
        if all(sum(g.LM)<=MX for g in F): res.append(frozenset(F))
    return res or None
E={}
order=sorted(range(N),key=lambda i:sum(Q[i][1].LM)); classes=[]
for i in order:
    for c in classes:
        if len(c)<CL:
            ok=True
            for j in c:
                k=(min(i,j),max(i,j))
                if k not in E: E[k]=edge(*k)
                if E[k] is None: ok=False;break
            if ok: c.append(i);break
    else: classes.append([i])
nedge=0
for c in classes:
    for i,j in I.combinations(sorted(c),2):
        conds=E[i,j]
        nedge+=1
        if all(conds): items.append(conds)
pol={};outl=[]
for cs in items:
    s=sorted(set(frozenset(pol.setdefault(g,len(pol)) for g in sorted(F,key=str)) for F in cs),key=lambda x:(len(x),sorted(x))); T=[]
    for x in s:
        if not any(y<=x for y in T): T.append(x)
    outl.append(T)
goal=(158-6-caps)//2-len(classes); text="%d %d %d\n"%(len(pol),len(outl),goal)
for g in pol: t=g.terms(); text+="%d "%len(t)+" ".join("%d %d %d %d"%(m+(int(c),)) for m,c in t)+"\n"
for T in outl: text+="%d\n"%len(T)+"".join("%d "%len(x)+" ".join(map(str,sorted(x)))+"\n" for x in T)
open('two_%d.txt'%n,'w').write(text); size=(len(Rs),caps,N,len(classes),ncond,nedge,len(pol),goal)
print('type',n,': good fours %d, common curves hold %d, generic places %d in %d classes, conditional items %d, pairs in classes %d, polynomials %d, items allowed %d'%size,'; degrees',dict(sorted(Counter(sum(g.LM) for g in pol).items())))
need(size==((8,0,38,22,594,31,9441,54),(9,0,8,8,646,0,15468,68),(12,0,66,23,559,82,7869,53),(12,6,30,18,561,21,5013,55))[n],'counts'); print('CLOSED: list written')
