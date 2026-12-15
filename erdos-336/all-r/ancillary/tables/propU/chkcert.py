# independent certificate checker: rebuild bottoms (t=1 worst: b = r+2-l-d), least subset sums by DP, cost, target.
import sys
bad=0; tot=0
for line in open(sys.argv[1]):
    if not line.startswith('CERT'): continue
    left,right=line.split('|'); a=left.split(); n,m,A=int(a[1]),int(a[2]),int(a[3])
    lens={}
    for t in a[4:]:
        v,l=map(int,t.split(':')); lens[v]=l
    x=list(map(int,right.split())); d1,i,d2,j,d3,k,claim=x
    r=n+m; TGT=r*(r+4)//3-m
    # sanity: values are the class values
    T=(3*A)%n; vals=[A,n-A,2*A,n-2*A,T,n-T]+([n+1] if (m==1 and A==1) else [])
    assert sorted(lens)==sorted(vals), (line)
    ms=[(d1,i),(d2,j)]+([(d3,k)] if k else [])
    ok=True; cost=0
    for v,c in ms:
        if c==0: continue
        if lens[v]<=0: ok=False
        b=r+2-lens[v]-v
        if v<n and b<2: ok=False
        cost+=c*b
    best={0:0}
    for v,c in ms:
        for _ in range(c):
            nb=dict(best)
            for p,s in best.items():
                q=(p+v)%n
                if q not in nb or s+v<nb[q]: nb[q]=s+v
            best=nb
    if len(best)<n: ok=False; M=0
    else: M=max(best.values())
    cost+=M+-(-(M+r)//n)
    tot+=1
    if not ok or cost>TGT or cost!=claim:
        bad+=1
        if bad<5: print("BAD",line.strip(),cost,TGT)
print("certificates",tot,"bad",bad)
