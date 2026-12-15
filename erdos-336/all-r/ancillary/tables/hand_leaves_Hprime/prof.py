# Written from the definitions only.
from math import gcd
def T_of(r): return r*(r+4)//3
def pairs(r,b):
    P=set()
    for d,bd in b.items():
        for i in range(bd, r+2-d): P.add((i,i+d))
    return P
def H_edges(r,b):
    P=pairs(r,b); E=set()
    for (x,y) in P:
        if y<=r: E.add((x,y))
    tops=[s for s in range(1,r+1) if (s,r+1) in P]
    for i,s1 in enumerate(tops):
        for s2 in tops[i+1:]:
            a,c=min(s1,s2),max(s1,s2)
            if (a+1,c+1) in P: E.add((a,c))
    return E
def connected(r,b):
    E=H_edges(r,b); par=list(range(r+1))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for x,y in E: par[f(x)]=f(y)
    return len({f(v) for v in range(1,r+1)})==1
def has_bcp(r,b):
    D=sorted(b)
    for i,p in enumerate(D):
        for q in D[i+1:]:
            if gcd(p,q)==1 and max(b[p],b[q])+p+q<=r+2: return True
    return False
def caseL(r,b):
    return all(2*d>r+3 for d in b if b[d]==1) and any(b[d]==1 for d in b) and not has_bcp(r,b) and connected(r,b)
def sumset(gens):  # gens: list of (bottom, diff) -> python int bitset of Minkowski sum
    S=1  # {0}
    for (bb,d) in gens: S=(S<<bb)|(S<<(bb+d))
    return S
def least_run_top(S,r):
    # least top of an r-run in bitset S
    full=(1<<r)-1; x=S; k=0
    # compute positions where r consecutive ones end
    y=S
    for i in range(1,r): y&= (S>>i)
    if y==0: return None
    low=(y & -y).bit_length()-1
    return low+r-1
def coverC(r,n,F,b):
    """cover form: F list of labels (with repetition); returns C or None if not covering Z/n"""
    INF=10**9; dist=[INF]*n; dist[0]=0
    for d in F:
        nd=dist[:]
        for x in range(n):
            if dist[x]<INF:
                y=(x+d)%n
                if dist[x]+d<nd[y]: nd[y]=dist[x]+d
        dist=nd
    if max(dist)>=INF: return None
    M=max(dist); sb=sum(b[d] for d in F)
    return sb+M+-(-(M+r)//n)
