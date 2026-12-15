# Check: cover form with any modulus d of bottom beta: F + N g_d, N=ceil((M+r)/d)-1,
# contains the run [M-d+1, M-d+r] shifted by sum_F b + beta*N, so least run top <= sum_F b + beta N + M - d + r.
import random,sys
sys.path.insert(0,'.'); from prof import *
random.seed(1); bad=0; tight=0; tests=0
for it in range(20000):
    r=random.randint(4,30); d=random.randint(2,r); beta=random.randint(1,r+1-d)
    k=random.randint(1,6); F=[]; bF={}
    for _ in range(k):
        e=random.randint(1,r); be=random.randint(1,r+1-e); F.append((be,e))
    INF=10**9; dist=[INF]*d; dist[0]=0
    for (be,e) in F:
        nd=dist[:]
        for x in range(d):
            if dist[x]<INF:
                y=(x+e)%d; nd[y]=min(nd[y],dist[x]+e)
        dist=nd
    if max(dist)>=INF: continue
    M=max(dist); N=-(-(M+r)//d)-1
    gens=F+[(beta,d)]*N; S=sumset(gens); t=least_run_top(S,r); tests+=1
    claim=sum(be for be,_ in F)+beta*N+M-d+r
    # also check the explicit run is inside S
    base=sum(be for be,_ in F)+beta*N
    ok=all((S>>(base+x))&1 for x in range(M-d+1,M-d+r+1))
    if t is None or t>claim or not ok: bad+=1; print("BAD",r,d,beta,F,M,N,t,claim)
    if t==claim: tight+=1
print("tests",tests,"bad",bad,"claim attained",tight)
