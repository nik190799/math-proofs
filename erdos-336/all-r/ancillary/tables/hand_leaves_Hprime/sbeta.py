# Theorem S' / S_beta real-profile sanity: random connected profiles with a label d0 (bottom beta), d0 <= (r+3)/2.
# the cover construction (cases N, U, S1, S2 best split) with modulus d0; cost C(F) + (beta-1)*N_copies vs T + d0 - r;
# the claimed run is verified by an explicit bitset sum for every tested profile.
import sys,random; sys.path.insert(0,'.'); from prof import *; from hprime import ledges
from math import gcd
def covA(r,b,m):
    l=ledges(r,b); L=[d for d in b if d%m]; best=None
    def tryF(F,tag):
        nonlocal best
        C=coverC(r,m,F,b)
        if C is None: return
        if best is None or C<best[0]: best=(C,tag,F)
    for d in L:
        g=gcd(d%m,m)
        if 2<=g<=m//2:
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
            if len(seen)==g: tryF([d]*(m//g-1)+tree,"N")
    units=[d for d in L if gcd(d%m,m)==1]
    for al in units:
        for be in units:
            c=(be%m)*pow(al%m,-1,m)%m
            if c in (1,m-1): continue
            cp=min(c,m-c); tryF([al]*(cp-1)+[be]*(-(-m//cp)-1),"U")
    if L and len(units)==len(L):
        a=units[0]%m
        if all(d%m in (a,m-a) for d in L):
            for d in L:
                if l.get(d,0)>=m-1: tryF([d]*(m-1),"S1")
            plus=[d for d in L if d%m==a]; minus=[d for d in L if d%m==m-a]
            if plus and minus:
                lp=max(l.get(d,0) for d in plus); lm=max(l.get(d,0) for d in minus)
                for dp in [d for d in plus if l.get(d,0)==lp]:
                    for dm in [d for d in minus if l.get(d,0)==lm]:
                        for i in range(m): tryF([dp]*i+[dm]*(m-1-i),"S2")
    return best
rng=random.Random(int(sys.argv[3])); r0,r1=int(sys.argv[1]),int(sys.argv[2]); beta=int(sys.argv[4])
for r in range(r0,r1+1):
    T=T_of(r); tested=0; fail=0; mins=None; tries=0
    while tested<int(sys.argv[5]) and tries<20000:
        tries+=1
        d0=rng.randint(2,(r+3)//2)
        if beta>r+1-d0: continue
        b={d0:beta}
        for _ in range(rng.randint(1,4)):
            d=rng.randint(1,r)
            if d!=d0: b[d]=rng.randint(max(1,(r+1-d)//2),r+1-d)
        if not connected(r,b): continue
        res=covA(r,b,d0)
        if res is None: print("NOCASE",r,b,d0); fail+=1; continue
        C,tag,F=res; tested+=1
        # recompute M, N and verify the run explicitly
        INF=10**9; dist=[INF]*d0; dist[0]=0
        for e in F:
            nd=dist[:]
            for x in range(d0):
                if dist[x]<INF: y=(x+e)%d0; nd[y]=min(nd[y],dist[x]+e)
            dist=nd
        M=max(dist); Ncp=-(-(M+r)//d0)-1
        top=least_run_top(sumset([(b[e],e) for e in F]+[(beta,d0)]*Ncp),r)
        claim=sum(b[e] for e in F)+beta*Ncp+M-d0+r
        assert top is not None and top<=claim
        s=(T-1)-claim
        if s<0: fail+=1; print("FAIL",r,b,d0,tag,claim,T-1)
        if mins is None or s<mins: mins=s
    print(r,"beta",beta,"tested",tested,"fail",fail,"min slack T-1-top",mins,flush=True)
