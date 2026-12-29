# Places of points off the line for P={0,+-a,+-b,+-c} at a generic ratio (Lemma 15). Writes curves.txt, deglines.txt.
import os,sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../five')
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
import itertools as I, sympy as sp
from collections import defaultdict,Counter
A,B,D=sp.symbols('a b d'); R3=sp.ring('a,b,d',sp.ZZ); ring,a,b,d=R3
z=ring(0); P=[z,2*a,-2*a,2*b,-2*b,2*d,-2*d]
def nm(p): return p if p.LC>0 else -p
Rs=[]
for R in I.combinations(P,4):
    ds=[nm(x-y) for x,y in I.combinations(R,2)]
    if len(set(ds))==6:
        c=set(('L',(x+y).quo_ground(2)) for x,y in I.combinations(R,2))|set(('C',r,e) for r in R for e in ds); Rs.append(c)
print("rainbow R",len(Rs)); Rs.sort(key=len)
pairs=set()
key=lambda c:(c[0],)+tuple(str(x) for x in c[1:])
best=None
for R1 in Rs:
    for R2 in Rs:
        if R1 is R2: continue
        # points hit R1 by c and, if c not in R2, R2 by e
        n=len(R1-R2)*len(R2)+20*len(R1&R2)
        if best is None or n<best[0]: best=(n,R1)
for c in best[1]:
    for R in sorted(Rs,key=lambda R:len(R)):
        if c not in R:
            for e in R:
                if c[0]=='L'==e[0] or (c[0]=='C'==e[0] and c[1]==e[1]): continue
                pairs.add(tuple(sorted((c,e),key=key)))
            break
    else: need(False,'common curve')
print("pairs",len(pairs))
pw=lambda c:c[1]**2-c[2]**2
def poly(c1,c2,c3):
    cs=[c for c in(c1,c2,c3) if c[0]=='C']; ls=[c for c in(c1,c2,c3) if c[0]=='L']
    if len(ls)>=2: return None
    if ls: return pw(cs[0])-pw(cs[1])-2*ls[0][1]*(cs[0][1]-cs[1][1])
    x,y,w=cs; return (y[1]-x[1])*(pw(w)-pw(x))-(w[1]-x[1])*(pw(y)-pw(x))
cache={}
def fac(p):
    p=nm(p.primitive()[1])
    if p not in cache: cache[p]=[nm(f) for f,_ in p.factor_list()[1]]
    return cache[p]
deg=set(); ds=[nm(x-y) for x,y in I.combinations(P,2)]
for x,y in I.combinations(set(ds),2):
    for q in(x-y,x+y): deg.add(nm(q.primitive()[1]))
for x in set(ds): deg.add(nm(x.primitive()[1]))
gen=[];lin=Counter();nl=defaultdict(set);res={}
for o in sorted(pairs,key=lambda o:tuple(map(key,o))):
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
        if not zero: conds.append(fs-deg)
        if len(conds)>=20: break      # the first 20 conditions are enough: fewer conditions can only leave more places
    if not conds: gen.append(o);continue
    res[o]=conds
print("generic",len(gen),"polynomials",len(cache),flush=True)
L=set(f for cs in res.values() for F in cs for f in F if sum(f.LM)==1); print("linear factors",len(L))

# exact list of the generic places (u, w=u^2+v^2) as rational functions of a,b,d
fld=ring.to_field() if hasattr(ring,'to_field') else None
def place(c1,c2):
    # circle (r,e): w-2ru+r^2-e^2=0 ; line L m: u=m.  return (unum,uden,wnum,wden)
    if c1[0]=='L': c1,c2=c2,c1
    if c2[0]=='L': u=(c2[1],ring(1))
    else: u=(pw(c2)-pw(c1),2*(c2[1]-c1[1]))
    r=c1[1]; w=(2*r*u[0]-pw(c1)*u[1],u[1]); return u,w
def eq(p,q): return all(x[0]*y[1]==x[1]*y[0] for x,y in zip(p,q))
G=[]; GO=[]
for o in gen:
    if o[0][0]=='L' and o[1][0]=='L': continue
    p=place(*o)
    if not any(eq(p,q) for q in G): G.append(p); GO.append(o)
print("generic places up to the sign of v:",len(G)); 
import re
OLD=set()
OLD|=set(l.strip() for l in open(HERE+'/lines205.txt')); need(len(OLD)==205,'list of lines')
need(OLD<=set(map(str,L)),'lines')
al={}
for o,cs in res.items():
    nl=[sorted(f for f in F if sum(f.LM)>1 or str(f) not in OLD) for F in cs]
    if all(nl): al[o]=nl
pol={}
for f in sorted({f for cs in al.values() for F in cs for f in F},key=lambda f:sorted((m,int(c)) for m,c in f.terms())): pol[f]=len(pol)
idx=pol.get
# drop conditions that contain another one (they are implied)
out=[]
for o,cs in al.items():
    S=[frozenset(idx(f) for f in F) for F in cs]; S=sorted(set(S),key=lambda x:(len(x),sorted(x))); T=[]
    for x in S:
        if not any(y<=x for y in T): T.append(x)
    out.append(T)
print("pairs off all lines",len(out),"polynomials",len(pol),"degrees",Counter(sum(f.LM) for f in pol),"conditions per pair",Counter(map(len,out)))
with open('curves.txt','w') as h:
    h.write("%d %d\n"%(len(pol),len(out)))
    for f in pol:
        t=f.terms(); h.write("%d "%len(t)+" ".join("%d %d %d %d"%(m+(int(c),)) for m,c in t)+"\n")
    for T in out: h.write("%d\n"%len(T)+"".join("%d "%len(x)+" ".join(map(str,sorted(x)))+"\n" for x in T))
with open('deglines.txt','w') as h:
    for f in sorted(map(str,deg)): h.write(f+"\n")
# the 16 generic places and the 715 pairs, as pairs of curves (for test_places.py): L or C, coefficients of a,b,d in the abscissa or centre, and in the radius
lf=lambda f:' '.join(str(int(f.coeff(x))) for x in(a,b,d))
with open('places.txt','w') as h:
    for o in GO+list(al): h.write(' '.join(c[0]+' '+' '.join(map(lf,c[1:])) for c in o)+"\n")
print("degenerate lines",len(deg)); need(len(deg)==49,'degenerate lines')

c=(len(Rs),len(G),len(out),len(pol)); print('counts',c); need(c==(20,16,715,15720),'counts')
print('CLOSED: 16 generic places, 715 pairs of curves with conditions')
