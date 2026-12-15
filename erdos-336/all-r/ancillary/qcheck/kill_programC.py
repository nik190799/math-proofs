# independent pair-kill list: {p,q} killed iff x copies of p, y of q (max bottoms r+1-d) have cost <= TGT
import sys
r,n=int(sys.argv[1]),int(sys.argv[2]); T=r*(r+4)//3; TGT=T+n-r
labs=[d for d in range(1,r+1) if d!=n and r+1-d>=(2 if d<n else 1)]
def lr(fam):
    best={0:0}
    for v,c in fam:
        for _ in range(c):
            nb=dict(best)
            for res,s in best.items():
                t=s+v
                if t%n not in nb or t<nb[t%n]: nb[t%n]=t
            best=nb
    return best
K=set()
for i,p in enumerate(labs):
    for q in labs[i+1:]:
        bp,bq=r+1-p,r+1-q; hit=False
        for x in range(0,n):
            if x*bp>TGT or hit: break
            for y in range(0,n):
                if x*bp+y*bq>TGT: break
                if x+y==0: continue
                b=lr([(p,x),(q,y)])
                if len(b)<n: continue
                M=max(b.values()); C=x*bp+y*bq+M+-(-(M+r)//n)
                if C<=TGT: hit=True; break
        if hit: K.add((p,q))
print(r,n,len(K))
if len(sys.argv)>3:
    R=set()
    for line in open(sys.argv[3]):
        prof=line.split('|')[0].split(); ds=sorted(int(a.split(':')[0]) for a in prof if int(a.split(':')[0])!=n)
        if len(ds)==2: R.add(tuple(ds))
    print('mine',len(K),'real',len(R),'mine-not-real',len(K-R),'real-not-mine',len(R-K))
