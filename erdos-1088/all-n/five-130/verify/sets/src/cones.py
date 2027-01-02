# Caps for the nonspecial points of S far out in narrow cones about multiples of 30 degrees (chapter lines5-sets.md: Lemma 11; for {0,1,2,3,4}: Lemma 12)
import sys
from math import sqrt
from itertools import combinations
from fractions import Fraction as F
import networkx as nx
def T_(A):return [t for t in combinations(A,3) if len({abs(x-y) for x,y in combinations(t,2)})==3]
dd=lambda q:{abs(x-y) for x,y in combinations(q,2)}
def alone(A):
    T=T_(A);E=[(t,s) for t in A for s in A];P={};hit=lambda es,q:any(x in q and y in q for x,y in es)
    for e,f in combinations(E,2):
        if e[0]==f[0] or e[1]==f[1]:continue
        t,s=e;p,q=f;r=F(t-p,s-q);b=((s*s-t*t)-(q*q-p*p))/F(2*(s-q));P.setdefault((r,b,-2*t+2*r*s,2*b*s-(s*s-t*t)),set()).update([e,f])
    return [k for k,v in P.items() if k!=(1,0,0,0) and all(hit(v,q) for q in T)]
def tang(d,k,c0,c1,E): # range of the difference of the coordinates across the direction u for two points at distance d whose coordinates along u differ by k*c+-E, c0<=c<=c1
    lo=max(0,k*c0-E);hi=k*c1+E
    if lo>d:return None
    return sqrt(max(0,d*d-hi*hi)),sqrt(d*d-lo*lo)
def oblique(A,c,h=.0006,R=512.): # Lemma 11 (a): largest number of points in an oblique cone on one side of l; a first point with cos in [c-h,c+h]; pairs |yz|=d, t-s=+-k
    T=T_(A);D=sorted(dd(A));al=set();H=(A[4]-A[0])/2;sn=sqrt(1-max(0,c-.02)**2)
    for d in D:
        for k in D:
            if k*(c-h)<=d+.2 and all(d in dd(q) or k in dd(q) for q in T):al.add((d,k))
        if any(all(t in q or d in dd(q) for q in T) for t in A):al.add((d,0))
    if not al:return 1
    m=max(d for d,_ in al);e=H*m/(R-H)*sn;f=H*H*sn*sn/(2*(R-2*H))+m*m/(2*(R-H));e1=e+f+1e-6;e2=2*e+f+1e-6   # errors: a pair with the first point, any pair
    assert 2*e1+e2<c-h and e2<.2,(e1,e2,c)   # so the differences t-s add up
    r1={x:tang(*x,c-h,c+h,e1) for x in al};r2={x:tang(*x,c-h,c+h,e2) for x in al};V=set()   # V: (label a, interval), |a|=k: all positions of a second point, in pieces shorter than .2
    for (d,k),r in r1.items():
        if r is None:continue
        n=int((r[1]-r[0])/.2)+1;g=[r[0]+(r[1]-r[0])*i/n for i in range(n+1)]
        for a in {k,-k}:
            for u,v in zip(g,g[1:]):V|={(a,u-1e-9,v+1e-9),(a,-v-1e-9,1e-9-u)}
    V=sorted(V)
    def ok(p,q):
        lo,hi=p[1]-q[2],p[2]-q[1];m=0 if lo<=0<=hi else min(abs(lo),abs(hi));M=max(abs(lo),abs(hi))
        return any(r and abs(p[0]-q[0])==k and m<=r[1] and r[0]<=M for (d,k),r in r2.items())
    assert not any(ok(p,p) for p in V)   # two points never have the same label and piece
    G=nx.Graph();G.add_nodes_from(V);G.add_edges_from((p,q) for p,q in combinations(V,2) if ok(p,q))
    return 1+max((len(x) for x in nx.find_cliques(G)),default=0)
def scan(A,deg): # all directions of the cone, step .001 in the angle
    from math import cos,pi
    return max(oblique(A,cos(deg*pi/180+i*.001)) for i in range(-62,63))
def vertical(A):
    T=T_(A);D=sorted(dd(A));E=[(t,s) for t in A for s in A];Dp=[];free=[]
    for d in D:
        R=[q for q in T if d not in dd(q)]
        if not R:free.append(d);continue
        # which edge sets are consistent with x'=x+d (d>0) for some x: (t'-t-d)(2x-t-t'+d)=C ; crude: all edges together
        Dp.append(d)
    if free:return None,free
    best=0
    for r in range(1,len(range(D[-1]+1))+1):
        if any(all(b-a in Dp for a,b in combinations((0,)+c,2)) for c in combinations(range(1,D[-1]+1),r-1)):best=r
    return best,free
from collections import defaultdict
def spor(A): # sporadic partners: x where two different maps meet and only the union of their edges meets all T
    # pairs (y,z), y=(x,.), z=(x',.), N'-N=v; an edge (t,s): N-N'=2xt-2x's+s^2-t^2. For every x where different maps meet: all edges valid at (x,x',v)
    T=T_(A);E=[(t,s) for t in A for s in A];P=set();hit=lambda es,q:any(a in q and b in q for a,b in es)
    for e,f in combinations(E,2):
        if e[0]==f[0] or e[1]==f[1]:continue
        t,s=e;p,q=f;r=F(t-p,s-q);b=F((s*s-t*t)-(q*q-p*p),2*(s-q));P.add((r,b,-2*t+2*r*s,2*b*s-(s*s-t*t)))
    P=list(P);mid={F(a+b,2) for a,b in combinations(A,2)};O=defaultdict(set)
    for m,n in combinations(P,2):
        if m[0]==n[0]:continue
        x=(n[1]-m[1])/(m[0]-n[0])
        if m[2]*x+m[3]!=n[2]*x+n[3] or x in mid:continue
        x1=m[0]*x+m[1];v=m[2]*x+m[3]
        if x1 in mid or (x1==x and v==0):continue
        es=[(t,s) for t,s in E if -v==2*x*t-2*x1*s+s*s-t*t]
        if all(hit(es,q) for q in T):O[x].add((x1,v))
    al=alone(A)
    for x in O:O[x]={(a,v) for a,v in O[x] if not any(k[0]*x+k[1]==a and k[2]*x+k[3]==v for k in al)}
    return {x:v for x,v in O.items() if v}
def degrees(A): # (largest number of partners of a point, largest number of partners with x'<=x): the points of a finite set are coloured in the order of x, so chi <= second+1
    al=alone(A);O=spor(A);xs=set(O)
    mid={F(a+b,2) for a,b in combinations(A,2)};brk=sorted({k[1]/(1-k[0]) for k in al if k[0]!=1}|xs)
    gen=[brk[0]-1]+[(a+b)/2 for a,b in zip(brk,brk[1:])]+[brk[-1]+1] if brk else [F(0)]
    m1=m2=0
    for x in list(gen)+[b for b in brk if b not in mid]:
        L=[(k[0]*x+k[1],k[2]*x+k[3]) for k in al if (k[0]*x+k[1],k[2]*x+k[3])!=(x,0)]+list(O.get(x,()));L=set(L)
        m1=max(m1,len(L));m2=max(m2,sum(a<=x for a,_ in L))
    return m1,m2,(float(min(xs)),float(max(xs))) if xs else None
def caps(A): # cap per cone about 30 (and 150), 60 (and 120) on one side of l; about 90 both sides together
    q,free=vertical(A);n,n2,xr=degrees(A);a,b=scan(A,30),scan(A,60)
    assert xr is None or max(map(abs,xr))<100   # sporadic partners never in the oblique cones (|x|>200 there)
    # hypotheses of Lemma 11: no distance and no pair in all good T (so no translation among the maps), no map that stays inside an oblique cone, small shifts
    T=T_(A);al=alone(A);assert not any(all(d in dd(q) for q in T) for d in dd(A)) and not any(.7<abs(k[0])<1.4 and k[0]!=-1 for k in al) and all(abs((k[0]-1)*F(A[0]+A[4],2)+k[1])+A[4]-A[0]<=20 for k in al),al   # 20/512 < .04
    return None if q is None else (a,b,max((n2+1)*q,2*(n+1)),scan(A,0))
def lowcheck(A): # Lemma 12: the possible relations of two far points in one cone about the direction of l (k = difference of the radii, t for k=0, d = |yz|) that hit all good T
    T=T_(A);R=set()
    for d in [None]+sorted(dd(A)):
        for k,t in [(None,None)]+[(0,t) for t in A]+[(k,None) for k in range(1,5)]:
            if all((d is not None and d in dd(q)) or (t is not None and t in q) or (k and k in dd(q)) for q in T):R.add((d,k))
    odd={(d,k) for d,k in R if k in(1,3)};rest=R-odd;ok={(d,k) for d,k in rest if d in(1,3)}
    S={g for g in range(0,9) if all(any(x+y==g for x in q for y in q) for q in T)}      # cone 0 against cone 180: t+s=g
    return rest-ok<={(2,0),(4,2),(2,4)} and S=={4}   # (2,4): |k|>d impossible
def rels(A): # relations (d,k) that hit all good T: d=|yz| or None, k = difference of the radii / cos, k=0: one edge (t,t)
    T=T_(A);R=set()
    for d in [None]+sorted(dd(A)):
        for k,t in [(None,None)]+[(0,t) for t in A]+[(k,None) for k in range(1,5)]:
            if all((d is not None and d in dd(q)) or (t is not None and t in q) or (k and k in dd(q)) for q in T):R.add((d,k))
    return R
def oblique01234(A,c): # Lemma 12: cap 13 (one side) of a narrow cone with cos=c: red = odd k, blue = |yz| in {1,2,3,4}, never five blue points
    R=rels(A);rest={(d,k) for d,k in R if k not in(1,3)};assert all(d is not None for d,k in rest)
    al={d:([0,1] if (d,None) in rest else [(k or 0)*c/d for D,k in rest if D==d and (k or 0)*c<=d+.1]) for d in (2,4)}   # |cos| of the angle between the pair and the radius
    assert (2,None) not in rest and (4,None) not in rest and min(abs(a-b) for a in al[2] for b in al[4])>.15,al
    return 13
def vert01234(A): # Lemma 12: both sides of the vertical cone together: 5*(n+1), n = largest number of red' partners (edges alone hit all T, no translation by 1 or 3) that are not later in the order
    al=[k for k in alone(A) if not(k[0]==1 and abs(k[1]) in(1,3) and k[2]==2*k[1] and k[3]==k[1]**2)];O=spor(A);assert len(alone(A))-len(al)==4
    # a class without red' pairs has at most 5 points: one side: distances in {1,2,3,4}; points p above, q below: q* = p or p+-1, p+-3 on one height
    W=range(-4,5);ok=lambda P,Q:all(abs(a-b) in(0,1,3) for a in P for b in Q)
    sub=[c for r in range(1,6) for c in combinations(W,r) if c[-1]-c[0]<=4];assert max(len(P)+len(Q) for P in sub for Q in sub if 0 in P and ok(P,Q))<=5
    mid={F(a+b,2) for a,b in combinations(A,2)};brk=sorted({k[1]/(1-k[0]) for k in al if k[0]!=1}|set(O)|{F(2)}|{(4-k[1])/(1+k[0]) for k in al if k[0]!=-1});gen=[brk[0]-1]+[(a+b)/2 for a,b in zip(brk,brk[1:])]+[brk[-1]+1]
    best=[]
    for key in (lambda x:(x,0),lambda x:(abs(x-2),x)):
        m=0
        for x in gen+[b for b in brk if b not in mid]:
            L={(k[0]*x+k[1],k[2]*x+k[3]) for k in al}|set(O.get(x,()));L.discard((x,0));m=max(m,sum(key(a)<=key(x) for a,_ in L))
        best.append(m)
    return 5*(min(best)+1),best
def total01234(A,mask): # families of cones: 0 and 180 (both sides): 26; 30,-30,150,-150: 26; 60,-60,120,-120: 26; 90 (both sides): vert01234
    from math import cos,pi
    if not lowcheck(A) or not five():return None
    T=T_(A);W={};fam={"0":(0,180),"30":(30,-30,150,-150),"60":(60,-60,120,-120),"90":(90,-90)}
    for d in(30,60):oblique01234(A,cos(d*pi/180))
    for x in(1.,.995):oblique01234(A,x)   # F_0: cosines between .995 and 1; the values are linear in the cosine
    n,n2,xr=degrees(A);assert xr is None or max(map(abs,xr))<50
    if mask&96:W["0"]=26
    if mask&17:W["30"]=26
    if mask&10:W["60"]=26
    if mask&4:W["90"]=vert01234(A)[0]
    def comp(a,b):
        if abs(a-b) in(60,300):return True
        v={(t,u):(t-A[2])*cos(a*pi/180)-(u-A[2])*cos(b*pi/180) for t in A for u in A}   # |yt|=|zu|: R-R' = v(t,u) up to .04
        return any(all(any(t in q and u in q and abs(w-w0)<=.1 for (t,u),w in v.items()) for q in T) for w0 in v.values())
    G=nx.Graph();[G.add_node(k,weight=v) for k,v in W.items()];G.add_edges_from((a,b) for a,b in combinations(W,2) if any(comp(x,y) for x in fam[a] for y in fam[b]))
    r=nx.max_weight_clique(G);total01234.last=(W,r[0],list(G.edges));return r[1]
def fams01234(A):
    total01234(A,127);W,_,ed=total01234.last;assert {frozenset(e) for e in ed}=={frozenset(('0','60')),frozenset(('30','90'))};return W
def total(A,mask): # mask bits: 1:30, 2:60, 4:90, 8:120, 16:150 degrees. joint cap for all points in these cones (both sides of l): max weight clique
    # two far points in different cones: |yz|=|yt| or |zt| only at an angle of 60 degrees; otherwise they are joined by a map (x,N)->(rho x+..,..) of alone(A) (or are mirror images), so cos' = rho cos up to the cone width
    if [x-A[0] for x in A]==[0,1,2,3,4]:return total01234(A,mask) if mask else 0
    from math import cos,pi
    c=caps(A)
    if c is None:return None
    W={}
    for bit,deg,cap in ((1,30,c[0]),(2,60,c[1]),(8,120,c[1]),(16,150,c[0])):
        if mask&bit:W[deg]=cap;W[-deg]=cap
    if mask&4:W[90]=c[2]
    if mask&32:W[0]=2*c[3]     # cone about the direction of l, both sides: twice the cap of one side (Lemma 11 (a), applied to each side)
    if mask&64:W[180]=2*c[3]
    R=[float(k[0]) for k in alone(A)]+[1.0];R+=[1/r for r in R];HW=.0601;I=lambda d:(cos(HW),1) if d==0 else (-1,-cos(HW)) if d==180 else sorted((cos(abs(d)*pi/180-HW),cos(abs(d)*pi/180+HW)))
    def comp(a,b):
        for x in ({a,-90} if a==90 else {a}):
            for y in ({b,-90} if b==90 else {b}):
                if abs(x-y) in (60,300):return True
        p,q=I(a),I(b)
        for r in R:
            l,h=sorted((r*p[0],r*p[1]))
            if l<=q[1]+.04 and q[0]-.04<=h:return True
        return False
    G=nx.Graph();[G.add_node(k,weight=v) for k,v in W.items()];G.add_edges_from((a,b) for a,b in combinations(W,2) if comp(a,b))
    return nx.max_weight_clique(G)[1] if W else 0
def five(): # exact: five points with all distances in {1,2,3,4} lie on a line (used for {0,1,2,3,4})
    for a in range(1,5):   # two of the points: (0,0),(a,0); the others (x,+-sqrt(Y)) with distances e,f from them; x,Y rational
        P=[]
        for e in range(1,5):
            for f in range(1,5):
                x=F(a*a+e*e-f*f,2*a);Y=e*e-x*x
                if Y==0:P.append((x,Y,1))
                elif Y>0:P+=[(x,Y,1),(x,Y,-1)]
        def ok(p,q):
            for D in range(1,5):
                g=p[1]+q[1]+(p[0]-q[0])**2-D*D   # = 2 y y'
                if g*g==4*p[1]*q[1] and (g==0 or (g>0)==(p[2]==q[2])):return True
            return False
        for p,q,r in combinations(P,3):
            if (p[1] or q[1] or r[1]) and ok(p,q) and ok(p,r) and ok(q,r):return False
    return True
if __name__=="__main__":
    A=[int(x) for x in sys.argv[1:6]];print("maps",[(str(k[0]),str(k[1])) for k in alone(A)],"caps 30/60/90(both sides)",caps(A),"degrees",degrees(A),"all cones",total(A,31))
