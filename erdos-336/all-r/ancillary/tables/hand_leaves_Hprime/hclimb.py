import sys,random; sys.path.insert(0,'.'); from prof import *; from hprime import *
r0,r1,restarts,steps,seed=map(int,sys.argv[1:6]); withN=len(sys.argv)>6
rng=random.Random(seed)
def valid(r,n,b):
    N=n//2
    if b.get(n)!=1 or 3*N not in b: return False
    if (N in b)!=withN: return False
    if any(b[d]==1 and d<n for d in b): return False
    return caseL(r,b)
def score(r,n,b):
    best,tg,cases=construct(r,b,n,3*(n//2))
    if best is None: return -10**6,None
    return tg-best[0],best[1]
for r in range(r0,r1+1):
    gmin=None; gw=None; fails=0; evals=0
    for rs in range(restarts):
        g=None
        for _ in range(5000):
            g=gen(r,rng,withN)
            if g: break
        if not g: break
        n,b=g; s,tag=score(r,n,b)
        for st in range(steps):
            bb=dict(b); mv=rng.random(); d=rng.randint(1,r)
            if mv<0.5 and d in bb and d!=n:
                bb[d]=min(r+1-d,max(1,bb[d]+rng.choice([-2,-1,1,1,2,3])))
            elif mv<0.75 and d not in bb:
                bb[d]=rng.randint(1,r+1-d)
            elif d in bb and d not in (n,3*(n//2)):
                del bb[d]
            else: continue
            if not valid(r,n,bb): continue
            s2,t2=score(r,n,bb); evals+=1
            if s2<=s: b,s,tag=bb,s2,t2
        if s<0: fails+=1; print("FAIL",r,n,b,s,tag,flush=True)
        if gmin is None or s<gmin: gmin=s; gw=(n,b,tag)
    print(r,"climb min slack",gmin,"at",gw,"fails",fails,"evals",evals,flush=True)
