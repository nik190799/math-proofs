# Lemma H' real-profile check: profiles in case L, n = d1 even, N = n/2, 3N <= r, 3N in D (N not in D unless WITHN).
# Builds Lemma H's F on Z/N (cases Nbar, Ubar, S1bar, S2bar with best split) with ONE copy of 3N as parity fixer,
# verifies the residue cover of Z/n directly, and compares C(F) with T+n-r.
import sys,random; sys.path.insert(0,'.'); from prof import *
from math import gcd
def ledges(r,b):
    E=H_edges(r,b); l={}
    for (x,y) in E: l[y-x]=l.get(y-x,0)+1
    return l
def construct(r,b,n,fixer):
    N=n//2; T=T_of(r); tg=T+n-r
    l=ledges(r,b); L=[d for d in b if d not in (n,N,3*N)]
    assert all(d%N for d in L)
    res={}
    best=None; cases=[]
    def tryF(F,tag):
        nonlocal best
        C=coverC(r,n,F+[fixer],b)
        if C is None: cases.append(("NOCOVER",tag)); return
        if best is None or C<best[0]: best=(C,tag)
    # Nbar
    for d in L:
        g=gcd(d%N,N)
        if 2<=g<=N//2:
            # Qbar image on Z/g: edges {y, y+e} for y < l_e (y in Z/n, phi coords), reduced mod g
            adj={}
            for e in L:
                for y in range(l.get(e,0)):
                    u=y%g; v=(y+e)%g
                    if u!=v: adj.setdefault(u,[]).append((v,e)); adj.setdefault(v,[]).append((u,e))
            seen={0}; st=[0]; tree=[]
            while st:
                u=st.pop()
                for v,e in adj.get(u,[]):
                    if v not in seen: seen.add(v); tree.append(e); st.append(v)
            if len(seen)<g: cases.append(("QbarDISC",d)); continue
            tryF([d]*(N//g-1)+tree,"Nbar")
    units=[d for d in L if gcd(d%N,N)==1]
    # Ubar
    for i,al in enumerate(units):
        for be in units:
            a=al%N; c=(be%N)*pow(a,-1,N)%N
            if c in (1,N-1): continue
            cp=min(c,N-c)
            tryF([al]*(cp-1)+[be]*(-(-N//cp)-1),"Ubar")
    # Sbar: all of L units == +-a
    if L and len(units)==len(L):
        a=units[0]%N
        if all(d%N in (a,N-a) for d in L):
            for d in L:
                if l.get(d,0)>=N-1: tryF([d]*(N-1),"S1bar")
            plus=[d for d in L if d%N==a]; minus=[d for d in L if d%N==N-a]
            lp=max([l.get(d,0) for d in plus],default=-1); lm=max([l.get(d,0) for d in minus],default=-1)
            for dp in [d for d in plus if l.get(d,0)==lp]:
                for dm in [d for d in minus if l.get(d,0)==lm]:
                    for i in range(N):
                        tryF([dp]*i+[dm]*(N-1-i),"S2bar")
            if not plus or not minus:
                cases.append(("S_onesided",))
    return best,tg,cases
def gen(r,rng,withN=False):
    ns=[n for n in range(2,r+1) if n%2==0 and 2*n>r+3 and 3*(n//2)<=r]
    if not ns: return None
    n=rng.choice(ns); N=n//2
    b={n:1, 3*N:rng.randint(1,r+1-3*N)}
    if withN: b[N]=rng.randint(2,r+1-N)
    k=rng.randint(1,6)
    for _ in range(k):
        d=rng.randint(1,r)
        if d in b or (d==N and not withN): continue
        lo=2 if d<n else 1
        if d<n or True:
            if lo>r+1-d: continue
            b[d]=rng.randint(lo,r+1-d)
    # case L: bottom-1 only for d with 2d>r+3 and d>=n (d1 = n)
    if any(b[d]==1 and d<n for d in b): return None
    if not caseL(r,b): return None
    return n,b
def minimize(r,n,b,rng,keep):
    b=dict(b); keys=list(b); rng.shuffle(keys)
    for d in keys:
        if d in keep: continue
        bb=dict(b); del bb[d]
        if caseL(r,bb): b=bb
    for d in list(b):
        if d==n: continue
        while b[d]<r+1-d:
            bb=dict(b); bb[d]+=1
            if caseL(r,bb): b=bb
            else: break
    return b
if __name__=="__main__":
    r0,r1,ntr,seed=map(int,sys.argv[1:5]); withN=len(sys.argv)>5
    rng=random.Random(seed)
    for r in range(r0,r1+1):
        tested=0; fail=0; minslack=None; worst=None; stats={}
        tries=0
        while tested<ntr and tries<200*ntr:
            tries+=1
            g=gen(r,rng,withN)
            if g is None: continue
            n,b=g; N=n//2
            b=minimize(r,n,b,rng,keep={n,3*N} | ({N} if withN else set()))
            best,tg,cases=construct(r,b,n,3*N)
            tested+=1
            for c in cases: stats[c[0]]=stats.get(c[0],0)+1
            if best is None or best[0]>tg:
                fail+=1; print("FAIL",r,n,b,best,tg,cases); continue
            s=tg-best[0]
            stats[best[1]]=stats.get(best[1],0)+1
            if minslack is None or s<minslack: minslack=s; worst=(n,b,best[1])
        print(r,"tested",tested,"fail",fail,"minslack",minslack,"worst",worst,"cases",stats,flush=True)
