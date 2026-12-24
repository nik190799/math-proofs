# every candidate whose ball touches a special line and where the 2D count exceeds LIM lies exactly on a special line (then the families apply)
import sys; LIM=int(sys.argv[1]) if len(sys.argv)>1 else 12
sys.argv=['x']
import count; from count import *
CC={str(P(k)):dedupe(v,P(k)) for k,v in cur.items() if k not in NOZERO and k not in SPECIAL}
F=[(P(k),str(P(k))) for k in cur if k not in NOZERO and k not in SPECIAL]
REL=[(1,-2,1),(1,-3,1),(3,-1,1),(3,1,1),(1,3,1),(2,1,1),(1,2,1),(3,0,1),(0,3,1),(1,1,-1)]   # A^i B^j = c : a=2b,a=3b,3a-b=360,3a+b,a+3b,2a+b,a+2b,a=120,b=120,a+b=180
from flint import fmpz_mpoly_ctx, Ordering
cx=fmpz_mpoly_ctx.get(['A','B'],Ordering.lex)
def lift(p,v):                    # univariate fmpz_poly -> mpoly in variable v
    return cx.from_dict({((k,0) if v==0 else (0,k)):int(c) for k,c in enumerate(p.coeffs()) if c})
ok=0
for k,a,b in cands():
    sp,nc,out=cnt(a,b)
    if not sp: continue
    pa=[acb(1)];pb=[acb(1)]
    for i in range(40): pa.append(pa[-1]*a); pb.append(pb[-1]*b)
    e=lambda f: sum((int(c)*pa[i]*pb[j] for (i,j),c in f.to_dict().items()),acb(0))
    L=[];n=0
    for f,s in F:
        if e(f).contains(0): L+=CC[s]
    for s_,z,q_ in PS:
        if all(e(x).contains(0) for x in q_): L.append((s_,z))
    p,q=sympoly(k[0]),sympoly(k[1]); proved=None
    for i,j,c in REL:
        v=(a**i if i>=0 else 1/a**(-i))*(b**j if j>=0 else 1/b**(-j))-c
        if not v.contains(0): continue
        # s(A,B)=A^i B^j - c with negative exponents cleared
        mon=lambda ii,jj:cx.from_dict({(ii,jj):1})
        ii,jj=max(i,0),max(j,0); i2,j2=max(-i,0),max(-j,0)
        s=mon(ii,jj)-c*mon(i2,j2)
        if i==0 or j==0:
            u,w_=(q,b) if i==0 else (p,a); m=j if i==0 else i
            if (fmpz_poly([-c]+[0]*(m-1)+[1]))%u==0: proved=(i,j,c); break
            continue
        r=lift(p,0).resultant(s,'A')                 # poly in B
        rq=fmpz_poly([0]*0+[0]) ; d=r.to_dict(); rB=fmpz_poly([int(d.get((0,m),0)) for m in range(max(x[1] for x in d)+1)])
        if rB%q!=0: continue
        others=[r2 for r2,_ in p.complex_roots() if not r2.overlaps(a)]
        if all(not ((r2**i if i>=0 else 1/r2**(-i))*(b**j if j>=0 else 1/b**(-j))-c).contains(0) for r2 in others):
            proved=(i,j,c); break
    print(len(L) if not proved else '-',round(float(a.arg().mid())*57.29577951,5),round(float(b.arg().mid())*57.29577951,5),'on line A^%d B^%d = %d'%proved if proved else 'NOT PROVED')
    ok+=proved is not None
print('SP candidates on a special line:',ok)
