# Lemma 4: largest number of points of S on the special circles through m (m in A, all other types aside) near m, by signed heights
# points: (type c, interval of signed height). every type carries: one point +-h; a mirrored pair; two points h,2h of one sign (Lemma 3 (ii))
import sys
from itertools import combinations,product
from fractions import Fraction as F
import near
XF=31. # x-coordinates at most rho/(2*XF+2)*2 : 31 for rho<=1/16, 15 for rho<=1/8 (r>=1)
def ivdist(p,q): # range of |pq| from the heights (x-coordinates at most rho/32 each)
    lo=max(0,max(p[0]-q[1],q[0]-p[1]));hi=max(abs(p[0]-q[1]),abs(p[1]-q[0]));e=(max(map(abs,p))+max(map(abs,q)))/XF
    return lo*.999,(hi*hi+e*e)**.5*1.001
def meet(a,b):return a[0]<=b[1] and b[0]<=a[1]
class Site:
    def __init__(s,A,m):
        s.A=A;s.m=m;s.TR=near.goods(A);s.op={}
        s.D=[(t,u) for t,u in combinations([t for t in A if t!=m],2) if abs(m-t)!=abs(m-u)]
    def opts(s,a,b): # (e, k-interval or None (free), same sign needed)
        if (a,b) in s.op:return s.op[a,b]
        m=s.m;U=[set(q) for q in s.TR if near.usable(q,m,a) and near.usable(q,m,b)];V=[set(q) for q in s.TR if m in q and a not in q and b not in q];o=[]
        for t in s.A:
            if t in(m,a,b) or any(t not in q for q in U):continue
            x=near.lam(m,a,t);y=near.lam(m,b,t)
            if x*y<=0:continue
            k=float(x/y);ok=all(t in q for q in V)
            if ok:o.append((t,(k*.995,k*1.005),False))
            elif 3.7<k<4.3 or 1/4.3<k<1/3.7:o.append((t,(k*.995,k*1.005),True))
        if not U:
            if not V:o.append((None,None,False))
            else:o+=[(None,(.995,1.005),False),(None,(3.7,4.3),True),(None,(1/4.3,1/3.7),True)]
        s.op[a,b]=o;return o
    def best(s,types,full=False): # largest number of points with every type of the list present
        best=0;arg=None;A,m=s.A,s.m
        # pts: list (type, sign, r, comp) r=(lo,hi) relative height in component comp ; e: dict pair -> common t
        def checks(P,E,new):
            n=len(P)
            # triples
            for i,j in combinations(range(n),2):
                for k in range(j+1,n):
                    if not({i,j,k}&new):continue
                    q=(i,j,k);ty=[P[x][0] for x in q]
                    if any(P[x][0]==P[y][0] and P[x][1]!=P[y][1] for x,y in combinations(q,2)):continue   # mirror images
                    hit={E.get((x,y)) for x,y in combinations(q,2)}
                    bad=any(t not in hit and u not in hit and not any(x in(t,u) and abs(m-x)==abs(t-u) for x in ty) for t,u in s.D)
                    four=m in A and any(t!=m and t not in ty and t not in hit for t in A)
                    if not bad and not four:continue
                    if len({P[x][3] for x in q})>1:continue   # heights not known
                    H=[tuple(sorted((P[x][1]*P[x][2][0],P[x][1]*P[x][2][1]))) for x in q];d=[ivdist(H[0],H[1]),ivdist(H[0],H[2]),ivdist(H[1],H[2])]
                    if bad and not any(meet(x,y) for x,y in combinations(d,2)):return False
                    if four:
                        z=(0.,0.);d4=d+[ivdist(h,z) for h in H]
                        if not any(meet(x,y) for x,y in combinations(d4,2)):return False
            return True
        def go(i,P,E,nc):
            nonlocal best,arg
            if len(P)+2*(len(types)-i)<=best:return
            if i==len(types):best=len(P);arg=[(str(p[0]),p[1],p[2],p[3]) for p in P];return
            c=types[i];prev=[]
            for p in P:
                if p[0] not in [x[0] for x in prev]:prev.append(p)
            for pat in (("pair","dbl+","dbl-","+","-") if m in A else ("pair","+","-")):   # m outside A: two points of one type are mirror images (Lemma 1)
                if pat in("dbl-","-") and not P:continue   # mirror image
                # relation of the first point of the new type (height h) to all points P; second point: mirror image or 2h
                sg=-1 if pat[-1]=="-" else 1
                news=[(sg,(1.,1.))]+([(-1,(1.,1.))] if pat=="pair" else [(sg,(1.97,2.03))] if pat[:3]=="dbl" else [])
                # choose options for every (new point, old point)
                def rel(j,Q,E2,comp,scale): # j: index in list of pairs; comp/scale: component of the new type (None: own)
                    pairs=[(n,o) for n in range(len(news)) for o in range(len(P))]
                    if j==len(pairs):
                        if comp is None:cc=nc;sc=(1.,1.)
                        else:cc=comp;sc=scale
                        N=[(c,g,(r[0]*sc[0],r[1]*sc[1]),cc) for g,r in news];R=Q+N;b=len(Q);E3=dict(E2)
                        if len(news)==2:E3[b,b+1]=c
                        if checks(R,E3,set(range(b,len(R)))):go(i+1,R,E3,nc+1)
                        return
                    n,o=pairs[j];p=Q[o];g,r=news[n]
                    for e,k,same in s.opts(p[0],c): # k = (height new)^2/(height old)^2
                        if same and p[1]!=g:continue
                        E3=dict(E2);E3[o,len(P)+n]=e
                        if k is None:rel(j+1,Q,E3,comp,scale);continue
                        # new height r*scale = sqrt(k)*p -> scale
                        sc=(p[2][0]*k[0]**.5/r[1],p[2][1]*k[1]**.5/r[0])
                        if comp is None or p[3]==comp:
                            z=sc if comp is None else (max(sc[0],scale[0]),min(sc[1],scale[1]))
                            if z[0]>z[1]*(1+1e-9):continue
                            rel(j+1,Q,E3,p[3],z)
                        else: # join component of p to comp: factor f for p[3]
                            f=(scale[0]/sc[1],scale[1]/sc[0]);Q2=[(x[0],x[1],(x[2][0]*f[0],x[2][1]*f[1]),comp) if x[3]==p[3] else x for x in Q];rel(j+1,Q2,E3,comp,scale)
                rel(0,P,E,None,None)
        go(0,[],{},0);return best,arg
def table(A,m,types):
    global XF;XF=31. if m in A else 15.
    # m outside A: the search takes one point or a mirrored pair of every type. This is complete if Lemma 1 gives mirror images. For another type Lemma 3 allows up to 4 points: at most 2 more than the search counts
    # m in A: the hypothesis of Lemma 3 (ii) holds for every type
    assert m not in A or all(any(len({abs(x-m),abs(y-m),abs(x-y)})==3 for x,y in combinations([t for t in A if t not in(m,c)],2)) for c in types)
    weak={c for c in types if m not in A and not near.only_mirror(near.goods(A),m,c,c)}
    S=Site(A,m);o={}
    for r in range(1,len(types)+1):
        for X in combinations(types,r):b=S.best(list(X))[0];o[X]=b+2*len(weak&set(X)) if b else 0
    return o
