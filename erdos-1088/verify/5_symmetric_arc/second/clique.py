# certified clique bound for rank-2 z's on a=kb, coordinates (point - P0)/b, b in boxes, numpy interval arithmetic (outward 1e-12)
import sys,pickle,itertools,numpy as np,networkx as nx
from math import pi
kk=int(sys.argv[1]); N=int(sys.argv[2]); bmax=pi/2/kk
two,pts=pickle.load(open('line%d.pkl'%kk,'rb')); pos={2:[-2,-1,0,1,2],3:[-3,-1,0,1,3]}[kk]
E=1e-12
class I:
    __slots__=('l','h')
    def __init__(s,l,h): s.l=l;s.h=h
    def w(l,h): e=E*(1+np.maximum(abs(l),abs(h))); return I(l-e,h+e)
    def __add__(a,b): b=mk(b); return I.w(a.l+b.l,a.h+b.h)
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+(-mk(b))
    def __mul__(a,b):
        b=mk(b); p=np.stack([a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]); return I.w(p.min(0),p.max(0))
    def sq(a):
        l=np.where((a.l<=0)&(a.h>=0),0,np.minimum(a.l**2,a.h**2)); return I.w(l,np.maximum(a.l**2,a.h**2))
    def inv(a):
        assert ((a.l>0)|(a.h<0)).all(); return I.w(1/a.h,1/a.l)
    def sqrt(a): return I.w(np.sqrt(np.maximum(a.l,0)),np.sqrt(np.maximum(a.h,0)))
def mk(x): return x if isinstance(x,I) else I(np.full(N,float(x)),np.full(N,float(x)))
e=np.linspace(0,bmax,N+1); lo,hi=e[:-1],e[1:]
def sinc(x): return np.where(abs(x)<1e-9,1.,np.sin(np.where(x==0,1,x))/np.where(x==0,1,x))
def SN(k): # sin(k b)/b, |k b|<=pi : k*sinc decreasing
    if k==0: return mk(0)
    a=abs(k); r=I.w(a*sinc(a*hi),a*sinc(a*lo)); return r if k>0 else -r
def CH(k): # 2 sin(kb/2)/b
    return SN(k/2)*2
def CM(k): # (cos kb -1)/b = -2 sin^2(kb/2)/b = - (2 sin(kb/2)/b) * sin(kb/2)
    a=abs(k)/2; return -(CH(abs(k))*I.w(np.sin(a*lo),np.sin(a*hi))) if k else mk(0)
def TAN(h): # tan(h b), and tan(hb)/b
    s=1 if h>0 else -1;a=abs(h); T=I.w(np.tan(a*lo),np.tan(a*hi)); 
    q=lambda x:np.where(x<1e-9,a,np.tan(a*np.where(x==0,1,x))/np.where(x==0,1,x)); U=I.w(q(lo),q(hi))
    return (T,U) if s>0 else (-T,-U)
Pt={k:(CM(k),SN(k)) for k in range(-13,14) if abs(k)*bmax<=pi+1e-9}
names=[]
def refl(m,i,j): # reflect P_m in line PiPj
    (x,y),(px,py),(qx,qy)=Pt[m],Pt[i],Pt[j]; ux,uy=qx-px,qy-py; L=(ux.sq()+uy.sq()).inv()
    t=((x-px)*ux+(y-py)*uy)*L; return (px+ux*t)*2-x,(py+uy*t)*2-y
for S in two:
    B=[c for c in S if c[0]=='B']; C=[c for c in S if c[0]=='C']
    if len(C)>=2:
        (_,i,d),(_,j,e2)=C[0],C[1]
        if d==e2 and i==-j: continue # axis
        ms=[m for m in {i-d,i+d}&{j-e2,j+e2}]
        if ms:
            assert len(ms)==1
            z=refl(ms[0],i,j) if abs(ms[0])*bmax<=pi+1e-9 else 'x'; names.append((S,z,mk(0))); continue
        (px,py),(qx,qy)=Pt[i],Pt[j]; ux,uy=qx-px,qy-py; r1,r2=CH(d),CH(e2)
        D2=CH(abs(i-j)).sq(); iv=D2.inv(); l=(D2+r1.sq()-r2.sq())*iv*0.5; h2=r1.sq()*iv-l.sq(); h=h2.sqrt()
        for s in (1,-1): names.append((S+(s,),(px+ux*l-uy*h*s,py+uy*l+ux*h*s),h2))
    else:
        i,j=B[0][1]; T,U=TAN((pos[i]+pos[j])/2); (_,k,d)=C[0]; (px,py)=Pt[k]; r=CH(d)
        # points (x, T x + U): (x-px)^2+(T x+U-py)^2=r^2
        w=U-py; a=T.sq()+1; bb=T*w-px; c=px.sq()+w.sq()-r.sq(); disc=bb.sq()-a*c; sq=disc.sqrt(); ia=a.inv()
        # other intersection known on unit circle? reflect: line passes through centre O: |z-Pk|=chord d
        for s in (1,-1): x=(sq*s-bb)*ia; names.append((S+(s,),(x,T*x+U),disc))
print(len(names),'names'); assert all(z!='x' for _,z,_ in names)
real=np.stack([h.h>=0 for _,_,h in names])
# drop names certified identically on circle: bisector (sum p) & circle (k,d): on circle when p/2 -k = +-d or p/2+-180
dist2=lambda a,b:(a[0]-b[0]).sq()+(a[1]-b[1]).sq()
toP=[[dist2(z,Pt[p]) for p in pos] for _,z,_ in names]
CP={(i,j):CH(abs(pos[i]-pos[j])).sq() for i,j in itertools.combinations(range(5),2)}
ov=lambda a,b:(a.l<=b.h)&(b.l<=a.h)
n=len(names); adj={}
pq=np.zeros((n,5,5,N),bool)
self_={}
for u in range(n):
    # name itself must satisfy all triples (sanity / prune)
    ok=np.ones(N,bool)
    for tr in itertools.combinations(range(5),3):
        D=[toP[u][i] for i in tr]+[CP[p] for p in itertools.combinations(tr,2)]
        q=np.zeros(N,bool)
        for x,y in itertools.combinations(D,2): q|=ov(x,y)
        ok&=q
    self_[u]=ok&real[u]
for u in range(n):
    for v in range(u+1,n):
        ok=self_[u]&self_[v]
        if not ok.any(): adj[u,v]=ok; continue
        zz=dist2(names[u][1],names[v][1])
        for i,j in itertools.combinations(range(5),2):
            D=[zz,toP[u][i],toP[u][j],toP[v][i],toP[v][j],CP[i,j]]; q=np.zeros(N,bool)
            for x,y in itertools.combinations(D,2): q|=ov(x,y)
            ok=ok&q
            if not ok.any(): break
        adj[u,v]=ok
res=[]
for m in range(N):
    G=nx.Graph(); G.add_nodes_from(u for u in range(n) if self_[u][m]); G.add_edges_from(k for k,a in adj.items() if a[m])
    res.append(max(map(len,nx.find_cliques(G)),default=0))
res=np.array(res); cnt=sum(self_[u].astype(int) for u in range(n))
import collections
print('a=%db'%kk,'N',N,'live names per box',cnt.min(),cnt.max(),'max clique',res.max(),'hist',sorted(collections.Counter(res.tolist()).items()))
deg=180/pi; big=[(round(lo[m]*deg,3),int(res[m])) for m in range(N) if res[m]>4]; print('clique>4 at deg',big[:70])
from math import atan
tot=0
for x,k in pts:
    b=2*atan(x); m=[q for q in range(N) if lo[q]-1e-9<=b<=hi[q]+1e-9]; w=max(res[q] for q in m)+k; tot=max(tot,w)
print('clique+special max',max(tot,res.max()))
