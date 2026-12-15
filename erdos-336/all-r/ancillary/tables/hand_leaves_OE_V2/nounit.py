from math import gcd
def pairK(n,e,h):
    best=None
    for y in range(n):
        P=sorted({(j*h)%n for j in range(y+1)})
        # least x: for each residue t, min i>=0 with t-i*e in P ; x = max over t
        # compute dist[t]: BFS backwards
        INF=10**9; dist=[INF]*n
        for p in P: dist[p]=0
        # dist[t]=min i: t - i e in P -> dist[t]=dist[t-e]+1 along cycles of +e
        changed=True
        g=gcd(e,n); L=n//g
        for s in range(g):
            cyc=[(s+i*e)%n for i in range(L)]
            if all(dist[t]==INF for t in cyc): break
            # two passes
            for _ in range(2):
                for idx in range(L):
                    t=cyc[idx]; pr=cyc[idx-1]
                    if dist[pr]+1<dist[t]: dist[t]=dist[pr]+1
        x=max(dist)
        if x>=INF: continue
        k=x+y
        best=k if best is None else min(best,k)
        if y>best: break
    return best
viol=0; shapebad=0; tot=0
for n in range(24,151,6):
    E=[e for e in range(1,n) if gcd(e,n)==2]; H=[h for h in range(1,n) if gcd(h,n)==3]
    for e in E:
        for h in H:
            tot+=1
            short=[(i,j) for i in range(-3,4) for j in range(-3,4) if (i,j)!=(0,0) and (i*e+j*h)%n==0]
            S=len(short)>0
            # shape: exists unit th with 2th=e, 3th=±h
            shp=any(gcd(t,n)==1 and (2*t-e)%n==0 and ((3*t-h)%n==0 or (3*t+h)%n==0) for t in range(n))
            if S!=shp: shapebad+=1; print("SHAPE",n,e,h,short,shp)
            if S and not all(abs(i)==3 and abs(j)==2 for i,j in short): print("ODDSHORT",n,e,h,short)
            if not S:
                K=pairK(n,e,h)
                if K>n/4+14.5: viol+=1; print("VIOL",n,e,h,K)
print("pairs",tot,"shapebad",shapebad,"viol",viol)
