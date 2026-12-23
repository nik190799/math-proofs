# All t in (0,1): cliques of the name family at every t0 where a non-generic compatibility can occur.
import sys, itertools, collections, time
import numpy as np
from flint import arb, fmpq, fmpz_poly as Z
from names import FAM
from special import allspecial, roots01, graph, clique
def zs(N,r):
    Zs=[];id=[]
    for k,(U,S,D) in enumerate(N):
        d=D(r); u=U(r)/d; s=S(r)/d; H=s-u*u
        if H<0: continue
        h=0. if H.contains(0) else float(H.sqrt().mid())
        for e in (1,-1): Zs.append((float(u.mid()),float(s.mid()),e*h)); id.append(k)
    return Zs,id
def run(fam):
    P=FAM[fam]; N,cu,F=allspecial(fam); N=[q for q,_ in N if q[1]*q[2]!=q[0]**2 and not (fam=='A' and q[0]==0)]
    R=sorted({round(float(r.mid()),14):r for f in F.values() for r in roots01(f)}.items()); pts=[0.]+[a for a,_ in R]+[1.]
    need=collections.defaultdict(set); gen=[]
    six=list(itertools.combinations(range(4),2))
    for a,b in zip(pts,pts[1:]):
        if b-a<1e-12: raise Exception
        t=fmpq(round((a+b)/2*2**40),2**40); r=arb(t); assert a<float(r.mid())<b
        Zs,id=zs(N,r); p=[float(q(r).mid()) for q in P]; A=np.array(Zs); 
        ok=graph(p,Zs); gen.append((len(clique(ok)),len(Zs)))
        fails=fail4(p,Zs)
        n=len(Zs)
        for i in range(n):
            for j in range(i):
                if not ok[i,j]:
                    key=(id[i],id[j]); f=[k for k in range(6) if fails[k][i,j]]; assert f
                    if not any(k in need[key] for k in f): need[key].add(f[0])
    print(fam,'names off line',len(N),'intervals',len(pts)-1,'generic (clique,points) max',max(gen),flush=True)
    polys={}
    for (a,b),ks in need.items():
        U,S,D=N[a]; U2,S2,D2=N[b]; H=S*D-U*U; H2=S2*D2-U2*U2
        for k in ks:
            i,j=six[k]; c=(P[i]-P[j])**2
            m=[(S-2*P[l]*U+P[l]**2*D,D) for l in (i,j)]+[(S2-2*P[l]*U2+P[l]**2*D2,D2) for l in (i,j)]+[(c,Z([1]))]
            L=[x[0]*y[1]-y[0]*x[1] for x,y in itertools.combinations(m,2)]
            E0=S*D2+S2*D-2*U*U2; HH=4*H*H2
            RR=[m[0][0]*D2,m[1][0]*D2,m[2][0]*D,m[3][0]*D,c*D*D2]
            L+=[(E0-x)**2-HH for x in RR]
            for q in L:
                if q==0: continue
                q=q//q.content() if q.degree()>=0 else q
                if q.leading_coefficient()<0: q=-q
                if q.degree()>0: polys[str(q)]=q
    print('pairs',len(need),'polys',len(polys),flush=True)
    fac={}
    for q in polys.values():
        for f,_ in q.factor()[1]:
            if f.degree()>0: fac[str(f)]=f
    print('irreducible',len(fac),'maxdeg',max(f.degree() for f in fac.values()),flush=True)
    T={}; sp0=set(pts)
    for f in fac.values():
        for r in roots01(f):
            k=round(float(r.mid()),14); assert k not in T, 'two different roots within 1e-14'
            if k in sp0: assert str(f) in F, 'non-special root within 1e-14 of a special one'
            T[k]=r
    sp=set(pts); T0=sorted(T); print('roots',len(T0),flush=True)
    H=collections.Counter(); best=[]
    for x in T0:
        r=T[x]
        if x in sp: continue
        Zs,_=zs(N,r); q=clique(graph([float(p(r).mid()) for p in P],Zs)); H[len(q)]+=1; best.append((len(q),x))
    print('clique histogram over non-special roots',sorted(H.items()),'top',sorted(best,reverse=True)[:8],flush=True); return T0,sp
def fail4(p,Zs,tol=1e-9):
    A=np.array(Zs); u,s,h=A.T; p=np.array(p); dz=s[:,None]-2*u[:,None]*p+p*p
    zz=s[:,None]+s[None]-2*u[:,None]*u[None]-2*h[:,None]*h[None]; T=tol*(1+s[:,None]+s[None]); out=[]
    for i,j in itertools.combinations(range(4),2):
        d=[zz,dz[:,None,i],dz[:,None,j],dz[None,:,i],dz[None,:,j],(p[i]-p[j])**2]; o=np.zeros(zz.shape,bool)
        for x,y in itertools.combinations(d,2): o=o|(abs(x-y)<T)
        out.append(~o)
    return out
if __name__=='__main__':
    for f in sys.argv[1]:
        t=time.time(); run(f); print('sec',round(time.time()-t))
