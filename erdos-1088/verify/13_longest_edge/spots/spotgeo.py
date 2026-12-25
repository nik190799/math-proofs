# spotgeo.py: planted geometric test of the Spot encoding. Real points in discs of radius RAD about the spots, built as intersections of circles/bisectors of earlier points,
# so many true equalities.  Checked: (E) every true equality has a variable (same macro class); (O) no O-clause violated; (C) where cap 3 is used the points are in an open half plane.
import sys,math,random,itertools as it
from spot47 import *
def run(name,RAD,N,seed=1):
    P=PT[name]; rnd=random.Random(seed); M,lev,D=macro(P); m=len(P); eqs=ve=vo=vc=nc=no=0; coll=0
    for _ in range(N):
        pts=[]
        def add(k,z):
            if math.dist(z,P[k])<=RAD and all(math.dist(z,p)>1e-5 for _,p in pts): pts.append((k,z)); return True
        for k in range(m): add(k,(P[k][0]+rnd.uniform(-.7,.7)*RAD,P[k][1]+rnd.uniform(-.7,.7)*RAD))
        for t in range(400):
            if len(pts)>=14: break
            k=rnd.randrange(m); c=[]                 # Newton for two random equations |z-x|=|z-y| or |z-x|=|u-v|
            for _ in range(2):
                if rnd.random()<.6: x,y=rnd.sample(pts,2); c.append((x[1],y[1],None))
                else: x,u,v=rnd.choice(pts),*rnd.sample(pts,2); c.append((x[1],None,math.dist(u[1],v[1])))
            z=[P[k][0]+rnd.uniform(-1,1)*RAD,P[k][1]+rnd.uniform(-1,1)*RAD]
            try:
                for _ in range(25):
                    F=[];J=[]
                    for x,y,r in c:
                        a=(z[0]-x[0])**2+(z[1]-x[1])**2
                        if y: F.append(a-(z[0]-y[0])**2-(z[1]-y[1])**2); J.append((2*(y[0]-x[0]),2*(y[1]-x[1])))
                        else: F.append(a-r*r); J.append((2*(z[0]-x[0]),2*(z[1]-x[1])))
                    d=J[0][0]*J[1][1]-J[0][1]*J[1][0]; z=[z[0]-(F[0]*J[1][1]-F[1]*J[0][1])/d,z[1]-(J[0][0]*F[1]-J[1][0]*F[0])/d]
                if max(map(abs,F))<1e-13 and abs(d)>1e-6: add(k,tuple(z))
            except (ZeroDivisionError,OverflowError): pass
        n=len(pts); d=lambda i,j: math.dist(pts[i][1],pts[j][1]); pr=list(it.combinations(range(n),2))
        for e,f in it.combinations(pr,2):
            if abs(d(*e)-d(*f))<1e-10: eqs+=1; ve+=M[pts[e[0]][0],pts[e[1]][0]]!=M[pts[f[0]][0],pts[f[1]][0]]
        for p,q in pr:
            if pts[p][0]!=pts[q][0]: continue
            o=pts[p][0]; L=[z for z in range(n) if pts[z][0]!=o and abs(d(z,p)-d(z,q))<1e-10]
            for z,w in it.combinations(L,2):
                if pts[z][0]!=pts[w][0]:
                    a=abs(math.atan2(P[pts[z][0]][1]-P[o][1],P[pts[z][0]][0]-P[o][0])-math.atan2(P[pts[w][0]][1]-P[o][1],P[pts[w][0]][0]-P[o][0]))%math.pi; a=min(a,math.pi-a); no+=1; vo+=a>.25
        for z in range(n):
            for l in range(1,len(lev)):
                L=[w for w in range(n) if pts[w][0]!=pts[z][0] and M[pts[z][0],pts[w][0]]==l]
                if len(L)<2: continue
                S={pts[w][0] for w in L}; f=lambda A,o:max(min(((x-o[0])*math.cos(t/99)+(y-o[1])*math.sin(t/99))/math.dist((x,y),o) for x,y in A) for t in range(622))
                if f([P[s] for s in S],P[pts[z][0]])>math.sin(.12): nc+=1; vc+=f([pts[w][1] for w in L],pts[z][1])<=0
    print(name,'radius',RAD,'sets',N,'| true equalities',eqs,'across classes',ve,'| O instances',no,'violated',vo,'| cap-3 circles',nc,'not in a half plane',vc,flush=True)
for nm in ('rhomb','pent'):
    for R in (.015,.05,.12): run(nm,R,60)
