# Bases 0,1,2,3 and 0,1,2,4: z may run on whole circles. Cells on all circles + isolated points; certified upper clique.
# All squared distances to base points are LINEAR in u on a circle: tested exactly (scaled integers in doubles). Only |zz'| uses rounding (padded).
import sys, math, itertools, collections, time
import numpy as np, networkx as nx
from fractions import Fraction as Fr
from flint import fmpz_poly as Z
from special import Vexact
from names import FAM
SC=2**20
def setup(base):
    f,k={'3':(Z([-1,3]),3),'4':(Z([-1,4]),4)}[base]      # family B at t=1/3, 1/4, scaled by k
    P=[0,1,2,k]; cu,V=Vexact('B',f); circ=[]; ax=[]
    q=lambda p:Fr(int(p.numer()) if 0 else 0)
    from flint import fmpq
    ev=lambda p:(lambda v:Fr(int(v.p),int(v.q)))(p(fmpq(1,k))) if p.degree()>=0 else Fr(0)
    for (a,b,c),_ in cu:
        a,b,c=map(ev,(a,b,c))
        if a==0: ax.append(c/b*k)
        else:
            cen=-b/2; R2=(c+cen*cen)*k*k; cen*=k; R=math.isqrt(int(R2)); assert R*R==R2 and cen.denominator==1; circ.append((int(cen),R))
    F=[(ev(U)/ev(D)*k,ev(S)/ev(D)*k*k) for U,S,D in V]
    F=[(u,s) for u,s in F if s-u*u>0]
    return P,sorted(set(circ)),ax,F
def cells(P,circ,F,n):
    """node: (curve id or -1, side, center c, slo..): u in [ul,uh], s = al*u+be exactly on circle; open flags at ends."""
    N=[]
    for k,(c,R) in enumerate(circ):
        brk={round(SC*R*math.cos(math.pi*i/n)) for i in range(n+1)}|{0,R*SC,-R*SC}
        # break at all exact special places so that they are cell ends of few cells
        b=sorted(brk)
        for lo,hi in zip(b,b[1:]):
            for sd in (1,-1): N.append((k,sd,c,R,Fr(lo,SC)+c,Fr(hi,SC)+c,lo==-R*SC,hi==R*SC))
    for u,s in F:
        for sd in (1,-1): N.append((-1,sd,None,s,u,u,False,False))
    return N
def graph(P,N):
    n=len(N); L=1
    for x in N:
        if x[0]<0: L=math.lcm(L,x[4].denominator,x[3].denominator)
    M=L*SC
    dl=np.zeros((4,n)); dh=np.zeros((4,n)); ol=np.zeros((4,n),bool); oh=np.zeros((4,n),bool)
    cen=np.zeros((4,n),bool)
    for a,x in enumerate(N):
        for i,p in enumerate(P):
            if x[0]<0: lo=hi=x[3]-2*x[4]*p+p*p; o1=o2=False
            else:
                g=lambda u:x[3]**2-x[2]**2+2*x[2]*u-2*u*p+p*p       # s=R^2-c^2+2cu
                lo,hi,o1,o2=g(x[4]),g(x[5]),x[6],x[7]
                if lo>hi: lo,hi,o1,o2=hi,lo,o2,o1
                if x[2]==p: o1=o2=False; cen[i,a]=True
            v=lo*M,hi*M; assert v[0].denominator==v[1].denominator==1 and abs(v[1])<2**52
            dl[i,a],dh[i,a]=float(v[0]),float(v[1]); ol[i,a],oh[i,a]=o1,o2
    side=np.array([x[1] for x in N]); cur=np.array([x[0] for x in N]); same=(cur[:,None]==cur[None])&(side[:,None]==side[None])&(cur[:,None]>=0)
    def meet(al,ah,ao,aO,bl,bh,bo,bO):      # intervals with open flags have a common value?
        return ((al<bh)|((al==bh)&~ao&~bO))&((bl<ah)|((bl==ah)&~bo&~aO))
    # |zz'|^2 padded
    ul=np.array([float(x[4]) for x in N]); uh=np.array([float(x[5]) for x in N])
    sl=np.zeros(n); sh=np.zeros(n); hl=np.zeros(n); hh=np.zeros(n)
    for a,x in enumerate(N):
        if x[0]<0: sl[a]=sh[a]=float(x[3]); h=math.sqrt(float(x[3]-x[4]**2)); hl[a]=hh[a]=h
        else:
            v=[math.sqrt(float(x[3]**2-(y-x[2])**2)) for y in x[4:6]]; hl[a],hh[a]=min(v),max(v)
            v=[float(x[3]**2-x[2]**2+2*x[2]*y) for y in x[4:6]]; sl[a],sh[a]=min(v),max(v)
    # all |u|,|h| <= 10, so with correctly rounded +,-,*,sqrt every |zz'|^2 below has error < 2e-12; the padding is 1e-11
    assert max(abs(v).max() for v in (ul,uh,hl,hh))<=10
    A=lambda v:v[:,None]; B=lambda v:v[None]
    def bydiff():   # (u-u')^2+(h-+h')^2
        dl_,dh_=A(ul)-B(uh),A(uh)-B(ul); 
        sg=side[:,None]*side[None]
        el=np.where(sg>0,A(hl)-B(hh),A(hl)+B(hl)); eh=np.where(sg>0,A(hh)-B(hl),A(hh)+B(hh))
        def sq(l,h): return np.where((l<=0)&(h>=0),0,np.minimum(l*l,h*h)),np.maximum(l*l,h*h)
        a,b=sq(dl_,dh_); c,d=sq(el,eh); return a+c,b+d
    zl,zh=bydiff(); zl=(zl-1e-11)*M; zh=(zh+1e-11)*M
    ok=np.ones((n,n),bool); no=np.zeros(n,bool)
    for i,j in itertools.combinations(range(4),2):
        C=float((P[i]-P[j])**2*M); full=np.full(n,C)
        own=meet(dl[i],dh[i],ol[i],oh[i],dl[j],dh[j],ol[j],oh[j])
        # same point: d_i=d_j means u=(pi+pj)/2 ; exact test instead of box test
        m=Fr(P[i]+P[j],2); own=np.array([ (x[4]<m or (x[4]==m and not x[6])) and (m<x[5] or (m==x[5] and not x[7])) for x in N])
        for k in (i,j): own=own|meet(dl[k],dh[k],ol[k],oh[k],full,full,no,no)
        o=A(own)|B(own)
        for k in (i,j):
            for l in (i,j):
                x=meet(A(dl[k]),A(dh[k]),A(ol[k]),A(oh[k]),B(dl[l]),B(dh[l]),B(ol[l]),B(oh[l]))
                if k==l: x=x&(~same|A(cen[k]))
                o=o|x
            o=o|((zl<=A(dh[k]))&(A(dl[k])<=zh))|((zl<=B(dh[k]))&(B(dl[k])<=zh))
        o=o|((zl<=C)&(C<=zh)); ok&=o
    return ok
def far(N):
    # base 0,1,2,3 only: leave out the cells all of whose points are at distance <= 1/7 from the point e where the circle meets the segment [0,3].
    # On a circle of radius R through e: |z-e|^2 = 2R|u-e| (exact).
    o=[]
    for x in N:
        if x[0]>=0:
            c,R=x[2],x[3]; e=c+R if c==0 else c-R
            if max(2*R*abs(x[4]-e),2*R*abs(x[5]-e))<=Fr(1,49): continue
        o.append(x)
    return o
def main(base,n,onlyfar=False):
    P,circ,ax,F=setup(base); N=cells(P,circ,F,n); N=far(N) if onlyfar else N; t=time.time(); ok=graph(P,N); assert (ok==ok.T).all()
    selfc=[N[a] for a in range(len(N)) if ok[a,a] and N[a][0]>=0]
    print('base',P,'circles',circ,'axis',ax,'isolated u,s',len(F),'nodes',len(N),'density',round(ok.mean(),4),'self-compatible cells',len(selfc))
    for x in selfc[:12]: print('   self',circ[x[0]],'side',x[1],float(x[4]),float(x[5]))
    np.fill_diagonal(ok,False); return N,ok,selfc
if __name__=='__main__':
    for b in sys.argv[1]:
        for n in map(int,sys.argv[2:]):
            N,ok,sc=main(b,n); print('  degree max',ok.sum(0).max(),'mean',ok.sum(0).mean(),flush=True)
