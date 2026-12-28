# pentagon_second.py: another encoding for small sets in discs, without directions. Used by pentagon_distance.py: solve(points, R, sizes); started alone: some controls.
import itertools,math,time,sys
import numpy as np
from pysat.solvers import Solver
def strip(ps,w):
    ps=[np.array(p,float) for p in ps]   # is there a strip of width w containing the 3 points? = min altitude <= w
    u=ps[1]-ps[0];v=ps[2]-ps[0];a=abs(u[0]*v[1]-u[1]*v[0]); L=max(np.linalg.norm(ps[i]-ps[j]) for i,j in((0,1),(0,2),(1,2)))
    return a<=w*L+1e-9
def halfplane(c,ps,R):
    an=sorted(math.atan2(p[1]-c[1],p[0]-c[0]) for p in ps); 
    if len(an)<2: return True
    gap=max([b-a for a,b in zip(an,an[1:])]+[an[0]+2*math.pi-an[-1]]); mind=min(math.dist(c,p) for p in ps)
    return gap>math.pi+2*math.asin(min(1,2*R/mind))
def solve(P,R,sz,drop=(),lim=None):
    cl=[k for k,s in enumerate(sz) for _ in range(s)]; n=len(cl); Pr=list(itertools.combinations(range(n),2))
    ix={}; 
    for t,(i,j) in enumerate(Pr): ix[i,j]=ix[j,i]=t
    dd=[math.dist(P[cl[i]],P[cl[j]]) for i,j in Pr]; c=itertools.count(1); T=next(c); C=[[T]]; m=len(Pr); E={}
    for a in range(m):
        E[a,a]=T
        for b in range(a+1,m): E[a,b]=E[b,a]=next(c) if abs(dd[a]-dd[b])<=4*R+1e-9 else -T
    for a,b,d in itertools.combinations(range(m),3):
        x,y,z=E[a,b],E[b,d],E[a,d]
        if sum(v==-T for v in(x,y,z))>=2: continue
        C+=[[-x,-y,z],[-x,-z,y],[-y,-z,x]]
    e=lambda p,q,r,s:E[ix[p,q],ix[r,s]]
    for Q in itertools.combinations(range(n),4):
        pr=[ix[x] for x in itertools.combinations(Q,2)]
        if 'tame' not in drop: C.append([E[x] for x in itertools.combinations(pr,2)])
        C.append([-E[pr[0],b] for b in pr[1:]])
    for t in itertools.combinations(range(n),3):
        if len({cl[i] for i in t})==1:
            pr=[ix[x] for x in itertools.combinations(t,2)]; C.append([E[x] for x in itertools.combinations(pr,2)])
    for x in range(n):
        o=[p for p in range(n) if p!=x]
        for Q in itertools.combinations(o,4):
            cs={cl[q] for q in Q}
            if cl[x] in cs: continue
            if halfplane(P[cl[x]],[P[k] for k in cs],R): C.append([-e(x,Q[0],x,q) for q in Q[1:]])
        for Q in itertools.combinations(o,5): C.append([-e(x,Q[0],x,q) for q in Q[1:]])
    for p,q in Pr:
        o=[z for z in range(n) if z not in(p,q)]
        for Q in itertools.combinations(o,4): C.append([-e(z,p,z,q) for z in Q])
        mid=(np.array(P[cl[p]])+np.array(P[cl[q]]))/2
        for z,w in itertools.combinations(o,2):
            if cl[z]!=cl[w] and not strip([P[cl[z]],P[cl[w]],mid],2*R): C.append([-e(z,p,z,q),-e(w,p,w,q)])
    for p,q,r in itertools.combinations(range(n),3):
        o=[z for z in range(n) if z not in(p,q,r)]
        for z,w in itertools.combinations(o,2): C.append([-e(z,p,z,q),-e(z,q,z,r),-e(w,p,w,q),-e(w,q,w,r)])
    # three points with the same two given distances from two points: at most 2
    for u,v in Pr:
        o=[z for z in range(n) if z not in(u,v)]
        for a,b,d in itertools.combinations(o,3): C.append([-e(u,a,u,b),-e(u,b,u,d),-e(v,a,v,b),-e(v,b,v,d)])
    for z,w in Pr:
        o=[(p,q) for p,q in Pr if len({p,q,z,w})==4]
        for (p,q),(u,v) in itertools.combinations(o,2):
            if len({p,q,u,v})<4: continue
            b=[-e(z,p,z,q),-e(w,p,w,q),-e(z,u,z,v),-e(w,u,w,v)]; C.append(b+[e(p,u,q,v)]); C.append(b+[e(p,v,q,u)])
    s=Solver('cadical153',bootstrap_with=C); r=s.solve(); s.delete(); return r
if __name__=='__main__':
    R1=1/(2*math.sin(math.radians(72))); P=[(R1*math.cos(math.radians(72*k)),R1*math.sin(math.radians(72*k))) for k in range(4)]
    for R in (.05,.09):
        for v in [(3,3,3,3),(4,4,4,2),(4,4,2,4),(4,3,3,2),(3,3,3,2),(3,3,2,3)]:
            t=time.time(); print('pent',R,v,solve(P,R,v),round(time.time()-t,1),flush=True)
    print('control notame',solve(P,.09,(3,3,3,3),('tame',)))
    print('control 2222',solve(P,.05,(2,2,2,2)))
    h=1/2; Q=[(h,0),(0,h),(-h,0),(0,-h)]
    for v in [(3,3,3,3),(4,4,2,2),(4,2,4,2),(4,3,3,2)]: print('square .06',v,solve(Q,.06,v),flush=True)
