# cross.py [LEVELS=5]: Claim C17: rigorous cover of the positions (outward-rounded interval arithmetic in numpy: every +,-,*,/,sqrt is correctly rounded by IEEE 754, then moved one ulp outwards).
# a=(0,0), b=(1,0), c=(x,y), y>=0, d=c+(2u,-(1-u^2))/(1+u^2), |u|<=1, d_y<=0. rho=1/46, dl=.0217.
import numpy as np, itertools as I, functools, sys, time
dn=lambda z:np.nextafter(z,-np.inf); up=lambda z:np.nextafter(z,np.inf)
class V:
    def __init__(s,l,h): s.l=l; s.h=h
    def __add__(s,o): o=iv(o); return V(dn(s.l+o.l),up(s.h+o.h))
    def __sub__(s,o): o=iv(o); return V(dn(s.l-o.h),up(s.h-o.l))
    def __mul__(s,o):
        o=iv(o); p=np.stack(np.broadcast_arrays(s.l*o.l,s.l*o.h,s.h*o.l,s.h*o.h)); return V(dn(p.min(0)),up(p.max(0)))
    def __truediv__(s,o):   # o>0
        o=iv(o); p=np.stack(np.broadcast_arrays(s.l/o.l,s.l/o.h,s.h/o.l,s.h/o.h)); return V(dn(p.min(0)),up(p.max(0)))
    def sq(s):
        a=np.abs(s.l); b=np.abs(s.h); lo=np.where((s.l<=0)&(s.h>=0),0,np.minimum(a,b)); hi=np.maximum(a,b); return V(np.maximum(0,dn(lo*lo)),up(hi*hi))
    def sqrt(s): return V(np.maximum(0,dn(np.sqrt(np.maximum(s.l,0)))),up(np.sqrt(s.h)))
def iv(o): return o if isinstance(o,V) else V(np.float64(o),np.float64(o))
rho_h=up(np.float64(1)/46); dl=np.float64(.0217)*(1+1e-15); T=1e-12     # all thresholds below are relaxed by T, far more than their own rounding error
def geom(B):
    x=V(B[:,0],B[:,1]); y=V(B[:,2],B[:,3]); u=V(B[:,4],B[:,5]); q=iv(1.)+u.sq()
    # monotone forms: 2u/(1+u^2) increasing on [-1,1]; (1-u^2)/(1+u^2) = 2/(1+u^2)-1
    f=lambda t:(iv(2.)*V(t,t))/(iv(1.)+V(t,t).sq()); sx=V(f(u.l).l,f(u.h).h); sy=iv(2.)/q-iv(1.)
    dx=x+sx; dy=y-sy
    ac=(x.sq()+y.sq()).sqrt(); bc=((x-1.).sq()+y.sq()).sqrt(); ad=(dx.sq()+dy.sq()).sqrt(); bd=((dx-1.).sq()+dy.sq()).sqrt()
    return x,y,dx,dy,ac,bc,ad,bd
r=float(rho_h)
def flags(p,q):
    """position flags of an end with distances p,q (intervals) from the ends of the other edge"""
    M=(p.l-q.h<=2*r+T)&(q.l-p.h<=2*r+T)
    E=((p.h>=1-r-T))|((q.h>=1-r-T))
    Non=(np.maximum(p.h,q.h)>=1-3*r-dl-T)           # a point with a radius >= 1-2rho within dl of a point of the near set
    Ap=(p.h>=1-3*r-2*dl-T)&(q.h>=1-3*r-2*dl-T)       # f=4: all radii of F are >= 1-2rho-2dl
    eM=(p.l<=q.h)&(q.l<=p.h); eE=(p.h>=1)|(q.h>=1)      # the end itself is on the bisector / is an extra
    return M*1+E*2+Non*4+Ap*8+eM*16+eE*32
S4=False
MODES=((0,1),(0,1))   # which kinds of F are allowed at ab, at cd: 0 cluster (or any two points at distance <= dl), 1 star
ROWS=[(8,3,2,2),(8,3,1,3),(8,2,2,3),(7,3,2,3),(6,3,2,4)]
@functools.lru_cache(None)
def side(row,k,fc,fd,star=False):
    """sizes (|X_c|,|X_d|) possible inside M u E u F of the edge ab with table row, k extras of ab close to a or b"""
    s,m,e,f=row; e-=k; out=set()
    def opts(fl):
        o=[]
        for mc in range(0,m+1 if fl&1 else 1):
            for ec in range(0,e+1 if fl&2 else 1):
                okF=1 if star or f==2 else fl&(8 if f==4 else 4)
                for g in range(0,f+1 if okF else 1):
                    n=mc+ec+g
                    if not 1<=n<=5: continue
                    # the end itself
                    if not ((mc and fl&16) or (ec and fl&32) or g): continue
                    if f>=3 and not star and g and (f-g)+n>5: continue        # F u X_c in B(c,rho+dl): D3
                    if star and g>=2 and (f-1-g)+n>5: continue
                    o.append((mc,ec,g,n))
        return o
    for A in opts(fc):
        for B in opts(fd):
            if A[0]+B[0]<=m and A[1]+B[1]<=e and A[2]+B[2]<=f:
                if star:                                          # F = p; q_1..q_{f-1}: p alone in its near set
                    if not ((A[2]<=1 and B[2]<=f-1) or (B[2]<=1 and A[2]<=f-1)): continue
                elif A[2] and B[2]: continue                      # a cluster meets one near set only
                out.add((A[3],B[3]))
    return frozenset(out)
def L39(p,q): return (p==5 and q>=4) or (q==5 and p>=4)
@functools.lru_cache(None)
def feas(fa,fb,fc,fd,ap,thin,modes=None):
    """ap: bits for ac,ad,bc,bd certainly >= .1423 (L39 usable); thin: bits certainly <=.45, +16*bits certainly <=.06"""
    out=set(); modes=modes or MODES
    for R in ROWS:
        for R2 in ROWS:
            if R[0]+R2[0]>15: continue
            for k in range(R[2]+1):
                for k2 in range(R2[2]+1):
                    if R[0]+k>8 or R2[0]+k2>8: continue
                    CD=[z for w in modes[0] if not (w and R[3]==4 and not S4) for z in side(R,k,fc,fd,w) if sum(z)==R2[0]+k2 and not L39(*z)]
                    AB=[z for w in modes[1] if not (w and R2[3]==4 and not S4) for z in side(R2,k2,fa,fb,w) if sum(z)==R[0]+k and not L39(*z)]
                    for (c,d) in CD:
                        for (a,b) in AB:
                            if a+b+c+d>15: continue
                            pr=((a,c,b,d),(a,d,b,c),(b,c,a,d),(b,d,a,c)); ok=True
                            for i,(p,q,p2,q2) in enumerate(pr):
                                if ap>>i&1 and L39(p,q): ok=False
                                if thin>>i&1:
                                    N=p+q; K=p2+q2
                                    if N>7 or (K>=7 and N>6) or (K>=9 and N>5): ok=False
                                if thin>>(i+4)&1 and p+q>5: ok=False
                            if ok: out.add((a,b,c,d))
    return frozenset(out)
def classify(B):
    x,y,dx,dy,ac,bc,ad,bd=geom(B)
    ok=(ac.l<=1)&(bc.l<=1)&(ad.l<=1)&(bd.l<=1)&(dy.l<=0)
    # segments cross: the crossing abscissa is in [0,1]:  x*(-dy)+dx*y in [0, y-dy]
    neg=V(-dy.h,-dy.l); num=x*neg+dx*y; den=y+neg; ok&=(num.h>=0)&(num.l<=den.h)
    fa=flags(ac,ad); fb=flags(bc,bd); fc=flags(ac,bc); fd=flags(ad,bd)
    D=(ac,ad,bc,bd); ap=sum((z.l>=.1423)*(1<<i) for i,z in enumerate(D)); th=sum((z.h<=.45)*(1<<i)+(z.h<=.06)*(16<<i) for i,z in enumerate(D))
    key=np.stack([fa,fb,fc,fd,ap,th],1)*1; res=[None]*len(B); u,inv=np.unique(key,axis=0,return_inverse=True); inv=inv.ravel()
    F=[feas(*map(int,k)) for k in u]; good=np.array([bool(f) for f in F])[inv]&ok
    return good,inv,F,(x,y,dx,dy,ac,bc,ad,bd)
def cover(levels=6,start=.04):
    g=lambda lo,hi:np.arange(int(round((hi-lo)/start)))*start+lo
    X,Y,U=np.meshgrid(g(0,1.0001),g(0,1.0001),g(-1,1.0001),indexing='ij'); X,Y,U=X.ravel(),Y.ravel(),U.ravel(); e=1e-9
    B=np.stack([X-e,X+start+e,Y-e,Y+start+e,U-e,U+start+e],1); B[:,4:]=np.clip(B[:,4:],-1,1); n=len(B)
    for l in range(levels):
        G,inv,F,g_=classify(B); B=B[G]; print('level',l,'boxes',n,'left',len(B),flush=True)
        if l<levels-1:
            m=(B[:,0::2]+B[:,1::2])/2; L=[]
            for w in I.product((0,1),repeat=3):
                Z=B.copy()
                for j in range(3): Z[:,2*j+1-w[j]]=m[:,j]
                L.append(Z)
            B=np.concatenate(L); n=len(B)
    G,inv,F,g_=classify(B); return B,inv,F,g_
FOUR=((2,4,2,4),(2,5,3,3),(3,3,2,5),(3,4,3,4))
def kinds(inv,F,g):
    """splits the boxes into kind (A) (one distance <= .4) and kind (B); checks the statement of the claim with the bounds of the enclosures"""
    D=[g[k] for k in (4,6,5,7)]                       # ac, ad, bc, bd
    lo=np.stack([z.l for z in D],1); hi=np.stack([z.h for z in D],1); A=hi.min(1)<=.4; j=hi.argmin(1); r=np.arange(len(j)); s=hi[r,j]; o=lo.copy(); o[r,j]=9
    P=[lambda v:v,lambda v:(v[0],v[1],v[3],v[2]),lambda v:(v[1],v[0],v[2],v[3]),lambda v:(v[1],v[0],v[3],v[2])]   # names changed so that the short distance is |ac|
    ok=all(any(all(p<=q for p,q in zip(w,P[k](v))) for w in FOUR) for k,i in {(int(j[i]),int(inv[i])) for i in np.nonzero(A)[0]} for v in F[i])
    three=all(min(v)>=3 for i in set(inv[~A]) for v in F[i])
    return A,float(s[A].max()),float(o.min(1)[A].min()),ok,three
if __name__=='__main__':
    t=time.time(); B,inv,F,g=cover(int(sys.argv[1]) if len(sys.argv)>1 else 5); A,s,o,ok,three=kinds(inv,F,g); print('MODES',MODES)
    print('kind A: boxes',A.sum(),'short distance <= %.4f, the others >= %.4f, one of the four size vectors in each entry:'%(s,o),ok); print('kind B: boxes',(~A).sum(),'all sizes >= 3:',three)
    good=s<=.109 and o>=.884 and ok and three; print('RESULT','as in Claim C17' if good else 'NOT AS CLAIMED','%.0fs'%(time.time()-t)); sys.exit(not good)
