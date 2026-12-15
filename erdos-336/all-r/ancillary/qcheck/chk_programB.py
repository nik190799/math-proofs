# independent checker for programB certificate lines. VEC: bottoms r+2-l-d; REF: per branch tm recompute ub (+helpers),
# BCP, and the family cost; for each refined vector every feasible branch must appear (BCP or covered).
import sys, math, re
def cost(n,r,F,bm):
    INF=10**18; a=[INF]*n; a[0]=0; sb=0
    for d,c in F:
        if d not in bm: return None
        sb+=c*bm[d]
        for _ in range(c):
            b=a[:]
            for t in range(n):
                if a[t]<INF:
                    u=(t+d)%n
                    if a[t]+d<b[u]: b[u]=a[t]+d
            a=b
    if max(a)>=INF: return None
    M=max(a); return sb+M+(M+r+n-1)//n
def parse_fam(desc):
    w=desc.split()[1:]; return [(int(x.split('x')[0]),int(x.split('x')[1])) for x in w]
def branches(n,r,L,tm):
    k=len(L); ub={}; hel=[]
    for a,(d,l) in enumerate(L):
        t=tm>>a&1; b=r+1+t-l-d; lo=2 if d<n else 1
        if b<lo: return None
        ub[d]=b
        if t: hel+= [l,l+d]
    for h in hel:
        if h==n: continue
        if h<1 or h>r: return None
        hb=r+1-h
        if h<n and hb<2: return None
        ub[h]=min(ub.get(h,hb),hb)
    return ub
def bcp(n,r,ub):
    V=list(ub.items())+[(n,1)]
    for i in range(len(V)):
        for j in range(i+1,len(V)):
            if math.gcd(V[i][0],V[j][0])==1 and max(V[i][1],V[j][1])+V[i][0]+V[j][0]<=r+2: return True
    return False
tdelta=int(sys.argv[2]) if len(sys.argv)>2 else 0
bad=0; nv=0; nr=0; refs={}
for line in open(sys.argv[1]):
    head,rest=line.split('|',1)
    kv=dict(x.split('=') for x in head.split()[1:]); n=int(kv['n']); m=int(kv['m']); A=int(kv['A']); r=n+m
    TGT=r*(r+4)//3-m-tdelta
    parts=rest.split('|'); L=[(int(x.split(':')[0]),int(x.split(':')[1])) for x in parts[0].split()]
    if line.startswith('VEC'):
        nv+=1; bm={d:r+2-l-d for d,l in L}
        c=cost(n,r,parse_fam(parts[2]),bm)
        if c is None or c>TGT: bad+=1; print("BAD",line.strip(),c)
    else:
        tm=int(kv['tm']); key=(n,m,A,tuple(L)); refs.setdefault(key,set()); refs[key].add(tm); nr+=1
        ub=branches(n,r,L,tm)
        if ub is None: bad+=1; print("BAD infeasible branch listed",line.strip()); continue
        if line.startswith('REFBCP'):
            if not bcp(n,r,ub): bad+=1; print("BAD no BCP",line.strip())
        else:
            if bcp(n,r,ub): pass
            c=cost(n,r,parse_fam(parts[2]),ub)
            if c is None or c>TGT: bad+=1; print("BAD ref cover",line.strip(),c)
missing=0
for (n,m,A,L),tms in refs.items():
    r=n+m
    for tm in range(1<<len(L)):
        if branches(n,r,list(L),tm) is not None and tm not in tms: missing+=1; print("MISSING branch",n,m,A,L,tm)
print(f"VEC checked {nv}, REF lines {nr}, refined vectors {len(refs)}, bad {bad}, missing branches {missing}")
