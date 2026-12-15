# independent brute force: every PC- (or Q-) feasible length vector in the box dominates a vector the engine evaluated
import sys, itertools, math
import numpy as np
n=int(sys.argv[1]); m=int(sys.argv[2]); model=sys.argv[3]; dump=sys.argv[4]; As=[int(a) for a in sys.argv[5].split(',')]
r=n+m
dumped={}
for line in open(dump):
    w=line.split(); a=int(w[0]); dumped.setdefault(a,[]).append(tuple(int(x.split(':')[1]) for x in w[1:]))
for A in As:
    labs=[]
    for d in range(1,r+1):
        if d==n: continue
        for j in (1,-1,2,-2,3,-3):
            if (d-j*A)%n==0: labs.append((d,j)); break
    lmax=[min(n,(r-d) if d<n else (r+1-d)) for d,j in labs]
    def starts(j): return [(q*A)%n for q in range(j)] if j>0 else [(-q*A)%n for q in range(1,-j+1)]
    def feas(L):
        g=n
        for (d,j),l in zip(labs,L):
            if l>0: g=math.gcd(g,d%n)
        if g!=1: return False
        if model=='PC':
            cov=[0]*n
            for (d,j),l in zip(labs,L):
                for s in starts(j):
                    for y in range(l): cov[(s+y)%n]=1
            return n-sum(cov)<=1
        par=list(range(n))
        def f(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        c=n
        for (d,j),l in zip(labs,L):
            for y in range(l):
                a,b=f(y),f((y+d)%n)
                if a!=b: par[a]=b; c-=1
        return c==1
    box=list(itertools.product(*[range(x+1) for x in lmax]))
    F=set(L for L in box if feas(L))
    mins=[L for L in F if all(L[i]==0 or tuple(L[:i])+(L[i]-1,)+tuple(L[i+1:]) not in F for i in range(len(L)))]
    D=np.array(dumped.get(A,[]))
    # engine dumps all universe labels in same order (d ascending) -- check
    bad=0
    for L in mins:
        if D.size==0 or not np.any(np.all(D<=np.array(L),axis=1)): bad+=1
    print(f"n={n} m={m} {model} A={A} labels={labs} box={len(box)} feasible={len(F)} minimal={len(mins)} engineVecs={len(D)} notDominated={bad}")
