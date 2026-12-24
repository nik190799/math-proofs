# every special t to 80 digits; every covering point recomputed to 80 digits (float prefilter in scaled coords, tol 1e-5), tolerance 1e-25
import sys,pickle,math,time
import numpy as np, mpmath as mp
from itertools import combinations
from flint import fmpz_poly as P, ctx
mp.mp.dps=80;ctx.dps=100
key=sys.argv[1];T,atoms,cov,sp=pickle.load(open('sp_%s.pkl'%key,'rb'));facs=pickle.load(open('fac_%s.pkl'%key,'rb'));L=max(T);m=mp.mpf(L)/2
def sinc(x): return mp.sin(x)/x if x!=0 else mp.mpf(1)
def geo(F,t,mm):   # scaled W: z=e^{imt}(1+tW)
    s=(lambda x:math.sin(x)/x if x else 1.0) if F is math else sinc
    S,C=F.sin,F.cos
    base={k:(-(k-mm)*S((k-mm)*t/2)*s((k-mm)*t/2),(k-mm)*s((k-mm)*t)) for k in T}
    return s,S,C,base
def inter(a,b,t,F,mm,g):
    s,S,C,base=g
    if a[0]=='A' and b[0]=='A': return None
    if a[0]=='A': a,b=b,a
    _,i,d=a;r=d*s(d*t/2)
    if b[0]=='A':
        h=b[1]
        bb=(b[1]*(1 if F is math else mp.mpf(1))/2-mm);de=(i-(bb+mm))*s((i-bb-mm)*t)
        n=(-S(bb*t),C(bb*t));u=(C(bb*t),S(bb*t));f=(base[i][0]-de*n[0],base[i][1]-de*n[1]);h2=r*r-de*de
    else:
        _,j,e=b
        if i==j:return None
        if j<i: i,j,d,e=j,i,e,d;r=d*s(d*t/2)
        r2=e*s(e*t/2);dd=(j-i)*s((j-i)*t/2);bb=((i+j)*(1 if F is math else mp.mpf(1))/2-mm)
        al=(dd*dd+r*r-r2*r2)/(2*dd);E=(-S(bb*t),C(bb*t));u=(C(bb*t),S(bb*t));f=(base[i][0]+al*E[0],base[i][1]+al*E[1]);h2=r*r-al*al
    return f,u,h2
def resid(a,W,t,g,mm,F):
    s,S,C,base=g
    if a[0]=='A':
        bb=(mm*0+a[1])/2-mm;return -bb*s(bb*t)-S(bb*t)*W[0]+C(bb*t)*W[1]
    _,i,d=a;return (W[0]-base[i][0])**2+(W[1]-base[i][1])**2-(d*s(d*t/2))**2
def points(t,atoms=atoms,cov=cov,small=mp.mpf(10)**-25):
    ft=float(t);fm=float(m);gf=geo(math,ft,fm);gm=geo(mp,t,m);out=[];near=mp.mpf(1)
    A=np.array([[0,-math.sin((a[1]/2-fm)*ft),math.cos((a[1]/2-fm)*ft),-(a[1]/2-fm)*gf[0]((a[1]/2-fm)*ft)] if a[0]=='A' else
        [1,-2*gf[3][a[1]][0],-2*gf[3][a[1]][1],gf[3][a[1]][0]**2+gf[3][a[1]][1]**2-(a[2]*gf[0](a[2]*ft/2))**2] for a in atoms])
    for a,b in combinations(atoms,2):
        q=inter(a,b,ft,math,fm,gf)
        if q is None or q[2]<-1e-9: continue
        h=math.sqrt(max(q[2],0));H=None
        for sg in (1,-1):
            w=(q[0][0]+sg*h*q[1][0],q[0][1]+sg*h*q[1][1])
            hit=np.abs(A@np.array([w[0]**2+w[1]**2,w[0],w[1],1]))<1e-5
            if not all(any(hit[k] for k in c) for c in cov): continue
            if H is None: Q=inter(a,b,t,mp,m,gm);H=0
            if Q[2]<-small: continue
            hh=mp.sqrt(Q[2]) if Q[2]>small else mp.mpf(0)
            W=(Q[0][0]+sg*hh*Q[1][0],Q[0][1]+sg*hh*Q[1][1])
            rs={k:abs(resid(atoms[k],W,t,gm,m,mp)) for k in range(len(atoms)) if hit[k]}
            for v in rs.values():
                if v>mp.mpf(10)**-18: near=min(near,v)
            if not all(any(k in rs and rs[k]<mp.mpf(10)**-18 for k in c) for c in cov): continue
            bad=[abs(W[0]-p[0])+abs(W[1]-p[1]) for p in gm[3].values()]+[abs(1+t*W[0])+abs(t*W[1])]
            if min(bad)<mp.mpf(10)**-12: continue
            if all(abs(W[0]-v[0])+abs(W[1]-v[1])>mp.mpf(10)**-12 for v in out): out.append(W)
    return out,near
def allspecial():
    ts=[]
    for f in facs:
        p=P(list(f));cy=p.is_cyclotomic()
        if cy: ts+=[(2*mp.pi*k/cy,'2pi*%d/%d'%(k,cy)) for k in range(1,cy) if math.gcd(k,cy)==1 and 2*k*L<cy]
        else:
            if list(f)!=list(f)[::-1] and list(f)!=[-x for x in f[::-1]]: continue  # irreducible with a unit root is self-reciprocal
            if not any(abs(abs(complex(float(r.real.mid()),float(r.imag.mid())))-1)<1e-9 for r,_ in p.complex_roots()): continue
            for r,_ in p.complex_roots():
                x=mp.mpf(r.real.mid().str(90,radius=False));y=mp.mpf(r.imag.mid().str(90,radius=False))
                if abs(x*x+y*y-1)<mp.mpf(10)**-40:
                    t=mp.atan2(y,x)
                    if 0<t<mp.pi/L: ts.append((t,'deg%d'%p.degree()))
    return sorted(ts,key=lambda x:x[0])
if __name__=='__main__':
    t0=time.time();ts=allspecial();raw={};info=[];nr=1
    for t,s in ts:
        Z,near=points(t);nr=min(nr,near);raw[len(Z)]=raw.get(len(Z),0)+1;info.append((len(Z),s,round(float(mp.degrees(t)),4)))
    assert len(ts)==len(sp)
    print(key,'special angles',len(ts),'histogram of point counts',dict(sorted(raw.items())),'smallest rejected residual %.1e'%float(nr))
    # line cap: z on bis (2T0=s) lies on a line through O (and p_{s/2} if s/2 in T)
    best=[]
    for t,nm in ts:
        Z,_=points(t); g=geo(mp,t,m); c={}; fr=0
        for W in Z:
            h=[a[1] for a in atoms if a[0]=='A' and abs(resid(a,W,t,g,m,mp))<mp.mpf(10)**-18]; assert len(h)<=1
            if h: c[h[0]]=c.get(h[0],0)+1
            else: fr+=1
        best.append((fr+sum(min(k,1 if s%2==0 and s//2 in T else 2) for s,k in c.items()),len(Z),nm,c))
    print('  LINE CAP: at most',max(best,key=lambda b:b[0]))
    print('  MAX',max(info),'%.0fs'%(time.time()-t0),flush=True)
