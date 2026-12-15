import sys, itertools
from math import gcd
n=int(sys.argv[1]); A=int(sys.argv[2]); fn=sys.argv[3]
for m in (0,1):
    r=n+m; T=(3*A)%n
    vals=[A,n-A,2*A,n-2*A,T,n-T]; js=[1,-1,2,-2,3,-3]
    if m==1 and A==1: vals.append(n+1); js.append(1)
    Lmax=[(r-v if v<n else r+1-v) for v in vals]
    for i in range(len(vals)):
        if abs(js[i])==3: Lmax[i]=min(Lmax[i],2-m)
    enum=[tuple(map(int,l.split()[2:])) for l in open(fn) if l.startswith('V %d '%m)]
    enumset=set(enum)
    def pc(l):
        cov=[0]*n
        for v,j,L in zip(vals,js,l):
            if L==0: continue
            starts=[i*A for i in range(j)] if j>0 else [-i*A for i in range(1,-j+1)]
            for s in starts:
                for t in range(min(L,n)): cov[(s+t)%n]=1
        return n-sum(cov)<=1
    bad=0; tot=0
    ranges=[range(L+1) for L in Lmax]
    for l in itertools.product(*ranges):
        g=n
        for v,L in zip(vals,l):
            if L>0: g=gcd(g,v)
        if g!=1 or not pc(l): continue
        tot+=1
        if not any(all(e[i]<=l[i] for i in range(len(l))) for e in enum):
            bad+=1
            if bad<5: print("NOT DOMINATED",m,l)
    print("n",n,"A",A,"m",m,"PC+gcd vectors",tot,"enumerated",len(enum),"not dominated",bad)
