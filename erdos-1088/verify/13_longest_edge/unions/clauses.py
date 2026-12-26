# clauses.py: clauses for first.py (Lemma 47). Each point of S carries its disc; there is a variable for each pair of pairs of points whose distances may be equal.
# T tame, I triples in one disc repeat a distance, C4/C caps for circles (4, and 3 on an open half circle), B bisector at most 3, O direction rule: two points outside a disc
# that both have equal distances from the same two points of the disc are seen from it in nearly the same direction (as a line).
# Classes of distances and angles are computed here from the coordinates of the pattern; the angle tolerance TOL is set by first.py for each pattern.
import sys, time, itertools as it, math
from pysat.solvers import Solver
s5=math.sqrt(5); s3=math.sqrt(3)
h=math.sqrt((5+s5)/8)/((1+s5)/2)      # side = 1/phi
pent=[(0,0),(1,0),((3-s5)/4, math.sin(math.radians(36))),((1+s5)/4, math.sin(math.radians(36))),(.5,-math.tan(math.radians(36))/2)]
cen=(sum(p[0] for p in pent)/5,sum(p[1] for p in pent)/5)
PT={'pent':pent+[cen],'rhomb':[(0,0),(1,0),(.5,s3/6),(.5,-s3/6),(.5,0)]}
TOL=.12   # set per pattern to asin(E/dmin)+.005
E=.03                                   # change of a distance: two discs of radius .015
def macro(P):
    m=len(P); D={(i,j):math.dist(P[i],P[j]) for i in range(m) for j in range(m)}
    vals=sorted(D.values()); lev=[vals[0]]
    for v in vals:
        if v-lev[-1]>1e-9: lev.append(v)
    # levels closer than 2E + .0005 are merged into one class (distances in one class MAY be equal, not in different ones): a sound relaxation
    cls=[0]
    for a,b in zip(lev,lev[1:]): cls.append(cls[-1]+(1 if b-a>=2*E+.0005 else 0))
    assert lev[1]>=2*E+.0005
    return {k:cls[min(range(len(lev)),key=lambda x:abs(lev[x]-v))] for k,v in D.items()},lev,D
def cnf(P,sz,rules):
    M,lev,D=macro(P); sp=[i for i,k in enumerate(sz) for _ in range(k)]; n=len(sp)
    key=lambda p,q:(p,q) if p<q else (q,p)
    cl=[]; var={}
    mac=lambda p,q:M[sp[p],sp[q]]
    pairs=list(it.combinations(range(n),2)); by={}
    for e in pairs: by.setdefault(mac(*e),[]).append(e)
    for L in by.values():
        for x,y in it.combinations(L,2): var[x,y]=var[y,x]=len(var)//2+1
        for x,y,z in it.permutations(L,3):
            if x<z: cl.append([-var[x,y],-var[y,z],var[x,z]])
    eq=lambda x,y: var.get((x,y))
    if 'T' in rules:
        for Q in it.combinations(range(n),4):
            cl.append([eq(x,y) for x,y in it.combinations(list(it.combinations(Q,2)),2) if eq(x,y)])
    if 'I' in rules:
        for Q in it.combinations(range(n),3):
            if len({sp[q] for q in Q})==1: x,y,z=it.combinations(Q,2); cl.append([eq(x,y),eq(x,z),eq(y,z)])
    for z in range(n):
        F={}
        for w in range(n):
            if sp[w]!=sp[z]: F.setdefault(mac(z,w),[]).append(w)
        for L in F.values():
            cap=4
            if 'C' in rules:                                      # half plane test: is there a direction u with <u,w-z> clearly > 0 for every spot
                S={sp[w] for w in L}; best=-9
                for k in range(3600):
                    t=k*math.pi/1800; best=max(best,min(((P[s][0]-P[sp[z]][0])*math.cos(t)+(P[s][1]-P[sp[z]][1])*math.sin(t))/D[s,sp[z]] for s in S))
                if best>TOL: cap=3   # TOL >= largest change of a direction                      # each direction moves < .1045
            if 'c' in rules or 'C' in rules:
                for Q in it.combinations(L,cap+1): cl.append([-eq(key(z,Q[i]),key(z,Q[i+1])) for i in range(cap)])
    for p,q in pairs:
        L=[z for z in range(n) if z!=p and z!=q and mac(z,p)==mac(z,q)]
        v={z:eq(key(z,p),key(z,q)) for z in L}
        if 'B' in rules:
            for Q in it.combinations(L,4): cl.append([-v[z] for z in Q])
        if 'O' in rules and sp[p]==sp[q]:
            for z,w in it.combinations(L,2):
                o=sp[p]
                if sp[z]!=o and sp[w]!=o and sp[z]!=sp[w]:
                    a=math.atan2(P[sp[z]][1]-P[o][1],P[sp[z]][0]-P[o][0])-math.atan2(P[sp[w]][1]-P[o][1],P[sp[w]][0]-P[o][0])
                    a=abs(a)%math.pi; a=min(a,math.pi-a)
                    if a>2*TOL: cl.append([-v[z],-v[w]])
    return cl,var,sp
def syms(P):   # the reflections of the pattern in x = 1/2 and y = 0, as permutations, and their products
    out=[]
    for sx in (0,1):
        for sy in (1,-1):
            g=[next((i for i,z in enumerate(P) if math.dist(z,((1-x) if sx else x,sy*y))<1e-9),None) for x,y in P]
            if None not in g: out.append(tuple(g))
    return out
