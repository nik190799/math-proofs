# independent checker for programC leaf certificates (own code): rebuild ub from (d, l, t), helpers, bounds, BCP, Q-connectivity
# and minimality, and the cover family's cost by explicit subset-sum residue sets. usage: chk_programC.py certfile [tdelta]
import sys, math
from math import gcd
f=sys.argv[1]; td=int(sys.argv[2]) if len(sys.argv)>2 else 0
def qconn(n,L):
    adj={v:set() for v in range(n)}
    for d,l in L.items():
        for y in range(min(l,n)):
            z=(y+d)%n; adj[y].add(z); adj[z].add(y)
    seen={0}; st=[0]
    while st:
        v=st.pop()
        for w in adj[v]:
            if w not in seen: seen.add(w); st.append(w)
    return len(seen)==n
def least_reps(n,fam):
    # fam: list of (value, count); least representative of each residue among subset sums
    best={0:0}
    for v,c in fam:
        for _ in range(c):
            nb=dict(best)
            for res,s in best.items():
                t=s+v; rr=t%n
                if rr not in nb or t<nb[rr]: nb[rr]=t
            best=nb
    return best
ok=bad=kills=bcps=0
for line in open(f):
    parts=[p.strip() for p in line.split('|')]
    r,n=map(int,parts[0].split()); T=r*(r+4)//3; TGT=T+n-r-td
    labs=[tuple(map(int,x.split(':'))) for x in parts[1].split()]
    L={d:l for d,l,t in labs}
    err=[]
    if not qconn(n,L): err.append('notQ')
    for d in L:
        L2=dict(L); L2[d]-=1
        if L2[d]==0: del L2[d]
        if qconn(n,L2): err.append('nonminimal')
    ub={}; hel=[]
    for d,l,t in labs:
        b=r+1+t-l-d
        if t==1 and b<2: err.append('t1b')
        if t==0 and b<(2 if d<n else 1): err.append('lo')
        ub[d]=b
        if t: hel+= [l,l+d]
    for h in hel:
        if h==n: continue
        if h>r or h<1: err.append('helper>r'); continue
        hb=r+1-h
        if h<n and hb<2: err.append('helperlo')
        ub[h]=min(ub.get(h,10**9),hb)
    tag=parts[3] if len(parts)>3 else ''
    V=list(ub.items())+[(n,1)]
    hasbcp=any(gcd(p,q)==1 and max(bp,bq)+p+q<=r+2 for i,(p,bp) in enumerate(V) for (q,bq) in V[i+1:])
    if tag=='BCP':
        if not hasbcp: err.append('BCPclaimfalse')
        bcps+=1
    else:
        if hasbcp: err.append('hasBCP')
        if tag=='KILL':
            kills+=1  # kill pairs are checked separately (killed pair at max bottoms)
        else:
            listed={int(a.split('/')[0]):int(a.split('/')[1]) for a in parts[3].split()}
            if listed!=ub: err.append('ubmismatch')
            desc=parts[4].split()[1:]
            fam=[(int(w.split('x')[0]),int(w.split('x')[1])) for w in desc]
            if any(v not in ub for v,c in fam): err.append('famlabel')
            else:
                br=least_reps(n,fam)
                if len(br)<n: err.append('notcover')
                else:
                    M=max(br.values()); C=sum(c*ub[v] for v,c in fam)+M+-(-(M+r)//n)
                    if C>TGT: err.append('cost')
    if err: bad+=1; print('BAD',err,line.strip()) if bad<10 else None
    else: ok+=1
print(f"{f}: lines {ok+bad} ok {ok} bad {bad} (of which KILL {kills}, BCP {bcps}) tdelta {td}")
