# number of distinct off-axis off-circle z that come only from systems with >=3 conditions, at each special b
import sys, math, collections, itertools
from special import *
def det3(M): return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
def solve(R):
    M=[r[:3] for r in R]; b=[r[3] for r in R]; D=det3(M); s=[]
    for k in range(3):
        N=[list(m) for m in M]
        for t in range(3): N[t][k]=b[t]
        s.append(det3(N))
    return D,s
RC={}; PO={}; BALLS=[]     # BALLS: (number of points, ball for e^{ib}) at each special b of the last call of extra
def roots(p,lim):   # cache is per lim
    k=str(p); PO[k]=p
    if RC.get('lim')!=lim: RC.clear(); RC['lim']=lim
    if k not in RC:
        RC[k]=[]
        for r,_ in p.complex_roots():
            if (abs(r)-1).contains(0) and r.real>0 and r.imag>0:
                if float(r.arg().mid())<math.radians(lim)-1e-12: RC[k].append(r)
    return RC[k]
def extra(m):
    X=[-m,-1,0,1,m]; T,S=systems(X); lim=90/m; gen=[]; at=collections.defaultdict(list); maxdeg=0; assert_=0
    for L,ch in S:
        c=([('L',L)] if L is not None else [])+[('C',)+y for y in ch]
        if len(c)<3: continue
        R=[row(y) for y in c]; D,(V,w,wb)=solve(R[:3])
        i0=0
        if D==0: print('zero det',L,ch); assert_+=1; continue
        G=w*wb-V*D-D*D
        for r in R[3:]: G=G.gcd(r[0]*V+r[1]*w+r[2]*wb-r[3]*D)
        if G==0:
            if V==0 or w==wb: continue
            gen.append((V,w,wb,D,(L,ch))); continue
        for p,_ in G.factor()[1]:
            maxdeg=max(maxdeg,p.degree())
            for k,r in enumerate(roots(p,lim)): at[(str(p),k)].append((V,w,wb,D,(L,ch)))
    g=[]; assert not gen and not assert_
    for t in gen:
        if not any(t[1]*o[3]==o[1]*t[3] for o in g): g.append(t)
    print('m',m,'generic from >=3 conditions:',len(g),'special b:',len(at),'maxdeg',maxdeg)
    H=collections.Counter(); top=[]; BALLS.clear()
    for (p,k),v in at.items():
        q=RC[p][k]; o=[]; pp=PO[p]
        for V,w,wb,D,s in v:
            d=D(q)
            if d.contains(0): raise Exception('D=0')
            if V%pp==0 or (w-wb)%pp==0: continue   # exact, pp irreducible primitive
            if not any(((w*y[1]-y[0]*D)%pp)==0 for y in o): o.append((w,D))
        H[len(o)]+=1; BALLS.append((len(o),q)); top.append((len(o),round(math.degrees(float(q.arg().mid())),6)))
    print(sorted(H.items())); print(sorted(top,reverse=True)[:8])
    return [(n,t) for n,t in top]
if __name__=='__main__':
    for m in (2,3): extra(m)
