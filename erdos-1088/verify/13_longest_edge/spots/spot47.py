# spot47.py PATTERN N RULES SOLVER: second encoding of Lemma 47 (spots). Points carry a spot; a variable per pair of pairs in the same macro class.
# T tame, I triples in a spot isosceles, C4/C circle caps, B bisector <=3, O direction rule. Macro classes, angles computed here from exact coordinates.
import sys, time, itertools as it, math
from pysat.solvers import Solver
s5=math.sqrt(5); s3=math.sqrt(3)
h=math.sqrt((5+s5)/8)/((1+s5)/2)      # side = 1/phi
pent=[(0,0),(1,0),((3-s5)/4, math.sin(math.radians(36))),((1+s5)/4, math.sin(math.radians(36))),(.5,-math.tan(math.radians(36))/2)]
cen=(sum(p[0] for p in pent)/5,sum(p[1] for p in pent)/5)
PT={'pent':pent+[cen],'rhomb':[(0,0),(1,0),(.5,s3/6),(.5,-s3/6),(.5,0)]}
E=.03                                   # change of a distance: two discs of radius .015
def macro(P):
    m=len(P); D={(i,j):math.dist(P[i],P[j]) for i in range(m) for j in range(m)}
    vals=sorted(D.values()); lev=[vals[0]]
    for v in vals:
        if v-lev[-1]>1e-9: lev.append(v)
    gap=min(b-a for a,b in zip(lev,lev[1:])); assert gap>2*E,gap
    return {k:min(range(len(lev)),key=lambda x:abs(lev[x]-v)) for k,v in D.items()},lev,D
def margins(P):
    M,lev,D=macro(P); m=len(P); dmin=lev[1]; w=math.asin(E/dmin); an=[]
    ang=lambda a,b: math.atan2(P[b][1]-P[a][1],P[b][0]-P[a][0])
    for a in range(m):
        for b,c in it.combinations([x for x in range(m) if x!=a],2):
            t=abs(ang(a,b)-ang(a,c))%math.pi; an.append(min(t,math.pi-t))
    pos=[x for x in an if x>1e-9]; return lev,dmin,w,2*w,math.degrees(min(pos))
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
                if best>math.sin(.12): cap=3                      # each direction moves < .1045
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
                    if a>.25: cl.append([-v[z],-v[w]])
    return cl,var,sp
def syms(P):
    M,_,_=macro(P); m=len(P); return [g for g in it.permutations(range(m)) if all(M[i,j]==M[g[i],g[j]] for i in range(m) for j in range(i))]
if __name__=='__main__':
    P=PT[sys.argv[1]]; N=int(sys.argv[2]); R=sys.argv[3]; sol=sys.argv[4]; lim=float(sys.argv[5])
    print('levels, dmin, w, 2w, least angle(deg):',margins(P)); G=syms(P); t0=time.time(); seen=set(); sat=[]
    for sz in it.product(range(6),repeat=len(P)):
        if sum(sz)!=N or sz!=max(tuple(sz[i] for i in g) for g in G): continue
        seen.add(sz); cl,var,sp=cnf(P,sz,R)
        with Solver(name=sol,bootstrap_with=cl) as s: r=s.solve()
        if r: sat.append(sz); print('SAT',sz,flush=True)
        if time.time()-t0>lim: print('TIME'); break
    print(sys.argv[1:],'group',len(G),'vectors',len(seen),'SAT',len(sat),'%.0f s'%(time.time()-t0))
    ok=not sat and time.time()-t0<=lim; print('IMPOSSIBLE for all vectors' if ok else 'NOT SHOWN'); sys.exit(0 if ok else 1)
