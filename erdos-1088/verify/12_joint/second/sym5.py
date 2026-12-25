# Families A and B at every parameter t. No sampling between roots, no interval cover.
# z off l lies on two crossing curves => u=U/D, s=S/D in Z(t). A pair is compatible at t iff the minimal polynomial f of t
# divides, for each of the six {p_i,p_j}, one of the 15 difference polynomials. All edges at f tested through a ring hom to F_p (nonzero mod p => nonzero).
import sys, itertools, time
import numpy as np, networkx as nx
from flint import fmpz_poly as Z, fmpz, nmod_poly
fam=sys.argv[1]
t=Z([0,1]); one=Z([1]); zero=Z([0])
P={'A':[-one,-t,t,one],'B':[zero,t,2*t,one],'S':[-one,-t,zero,t,one]}[fam]
bad=[3*t-1] if fam=='A' else [3*t-1,2*t-1] if fam=='S' else [3*t-1,4*t-1,3*t-2]        # treated in circles.cpp
if fam=='B': bad.append(2*t-1)
bad+= [t,t-1]
g2=lambda i,j:(P[i]-P[j])**2
trip=[T for T in itertools.combinations(range(len(P)),3) if not(fam=='B' and T==(0,1,2)) and not (fam=='S' and T in((0,2,4),(1,2,3)))]
# atoms a*u*2 ... : M: 2u=m  ; C: s-2pu+p^2-g2=0
key=lambda a:(a[0],)+tuple(tuple(int(c) for c in x.coeffs()) for x in a[1:])
def atl(T):
    d={}
    for i,j in itertools.combinations(T,2):
        a=('M',P[i]+P[j]); d[key(a)]=a
    for i in T:
        for x,y in itertools.combinations(T,2):
            a=('C',P[i],g2(x,y)); d[key(a)]=a
    return d
AT=[atl(T) for T in trip]
def red(U,S,D):
    g=U.gcd(S).gcd(D)
    U,S,D=U//g,S//g,D//g
    if D.coeffs()[-1]<0: U,S,D=-U,-S,-D
    return U,S,D
names={}
for x,y in itertools.combinations(range(len(trip)),2):
    for a in AT[x].values():
        for b in AT[y].values():
            if a[0]=='M' and b[0]=='M': continue
            if a[0]=='C' and b[0]=='M': a1,b1=b,a
            else: a1,b1=a,b
            if a1[0]=='M':
                m=a1[1]; p,g=b1[1:]            # u=m/2, s=2pu-p^2+g = pm-p^2+g
                U,S,D=m,2*(p*m-p*p+g),Z([2])
            else:
                p,g=a1[1:]; q,k=b1[1:]
                if p==q: continue              # concentric: equal or disjoint
                # s=2pu-p^2+g=2qu-q^2+k => 2(p-q)u = p^2-g-q^2+k
                N=p*p-g-q*q+k; U=N; D=2*(p-q); S=2*p*N+(g-p*p)*D
            U,S,D=red(U,S,D)
            names[tuple(tuple(int(c) for c in X.coeffs()) for X in(U,S,D))]=(U,S,D)
NM=list(names.values()); print(fam,'crossing names',len(NM),flush=True)
def d2(n,i): U,S,D=n; return S-2*P[i]*U+P[i]*P[i]*D     # times 1/D
def val(n,T):  # product of 12 atoms
    r=one
    for a in atl(T).values():
        r*= (2*n[0]-a[1]*n[2]) if a[0]=='M' else (n[1]-2*a[1]*n[0]+(a[1]*a[1]-a[2])*n[2])
        if r==0: break
    return r
def facs(G):
    return [f for f,e in G.factor()[1] if f.degree()>0 and f not in bad and -f not in bad]
from fractions import Fraction
def ev(p,x):
    r=0*x
    for c in reversed(p.coeffs()): r=r*x+int(c)
    return r
from flint import arb, fmpq, ctx
ctx.prec=200
def realroots(f):
    rs=[]                                  # certified balls; a real root is returned with imaginary part exactly 0
    for z,_ in f.complex_roots():
        if z.imag!=0: assert not z.imag.contains(0); continue
        r=z.real
        if r>0 and r<1: rs.append(r)
        else: assert r<0 or r>1 or f(0)==0 or f(1)==0
    return rs
rc={}
def RR(f):
    k=str(f)
    if k not in rc: rc[k]=realroots(f)
    return rc[k]
gen=[];spec={}   # f-> list of extra names
fobj={}
for n in NM:
    if fam=='A' and n[0]==0: continue      # on axis
    G=zero
    for T in trip: G=G.gcd(val(n,T))
    H=n[1]*n[2]-n[0]*n[0]
    if G==0:
        if H==0: continue
        if all(H(fmpq(k,997))<0 for k in range(1,997)) and not any(RR(f) for f in facs(H)): continue
        gen.append(n)
    else:
        for f in facs(G):
            if RR(f): spec.setdefault(str(f),[]).append(n); fobj[str(f)]=f
print('generic names',len(gen),'special f from names',len(spec),'roots',sum(len(RR(fobj[k])) for k in spec),flush=True)
# pair part
def six(n,m,i,j):
    Dn,Dm=n[2],m[2]; q=Dn*Dm
    a,b,c,e=d2(n,i)*Dm,d2(n,j)*Dm,d2(m,i)*Dn,d2(m,j)*Dn; g=g2(i,j)*q
    L=[a,b,c,e,g]; r=one
    for x,y in itertools.combinations(L,2):
        r*=x-y
        if r==0: return r
    B=n[1]*Dm+m[1]*Dn-2*n[0]*m[0]; HH=4*(n[1]*Dn-n[0]**2)*(m[1]*Dm-m[0]**2)
    for x in L:
        r*=(B-x)**2-HH
        if r==0: return r
    return r
genE=set(); t0=time.time(); npf=0
for x,y in itertools.combinations(range(len(gen)),2):
    G=zero
    for i,j in itertools.combinations(range(len(P)),2):
        G=G.gcd(six(gen[x],gen[y],i,j))
        if G!=0 and G.degree()==0: break
    if G==0: genE.add((x,y))
    else:
        for f in facs(G):
            if RR(f): fobj[str(f)]=f; npf+=1
print('generic edges(sign-blind)',len(genE),'all special f',len(fobj),'roots in (0,1)',sum(len(RR(f)) for f in fobj.values()),'time',round(time.time()-t0),flush=True)
g=nx.Graph(); g.add_nodes_from((x,s) for x in range(len(gen)) for s in(0,1))
g.add_edges_from(((x,0),(x,1)) for x in range(len(gen)))
for x,y in genE:
    for s in(0,1):
        for r in(0,1): g.add_edge((x,s),(y,r))
print('GENERIC t: max clique, sign-blind and reality-blind bound:',max(map(len,nx.find_cliques(g))),flush=True)
# at special f
import random
random.seed(5)
def isprime(n):
    return bool(fmpz(n).is_prime())
def hom(f):
    while 1:
        p=random.randrange(2**30,2**31-1)|1
        if not isprime(p): continue
        fp=nmod_poly([int(c)%p for c in f.coeffs()],p)
        if fp.degree()<f.degree(): continue
        for h,e in fp.factor()[1]:
            if h.degree()==1:
                a=(-int(h[0])*pow(int(h[1]),-1,p))%p
                yield p,a
def evm(q,a,p):
    r=0
    for c in reversed(q.coeffs()): r=(r*a+int(c))%p
    return r
best={};tot=0;out=[]
for k,f in fobj.items():
    nodes0=gen+spec.get(k,[])
    for p,a in hom(f):
        ds=[evm(n[2],a,p) for n in nodes0]
        if all(ds): break
    iv=[pow(d,-1,p) for d in ds]
    um=[evm(n[0],a,p)*v%p for n,v in zip(nodes0,iv)]; sm=[evm(n[1],a,p)*v%p for n,v in zip(nodes0,iv)]
    # exact merge
    seen={};keep=[]
    for x,(u,s) in enumerate(zip(um,sm)):
        for y in seen.get((u,s),[]):
            A,Bn=nodes0[x],nodes0[y]
            if (A[0]*Bn[2]-Bn[0]*A[2])%f==0 and (A[1]*Bn[2]-Bn[1]*A[2])%f==0: break
        else: seen.setdefault((u,s),[]).append(x); keep.append(x)
    if fam=='A': keep=[x for x in keep if nodes0[x][0]%f!=0]
    for r in RR(f):
        tot+=1
        ur={x:ev(nodes0[x][0],r)/ev(nodes0[x][2],r) for x in keep}; sr={x:ev(nodes0[x][1],r)/ev(nodes0[x][2],r) for x in keep}
        h2={x:sr[x]-ur[x]*ur[x] for x in keep}; K=[]
        for x in keep:                     # keep the points off the line: h^2 > 0, or h^2 = 0 excluded exactly
            if h2[x]<0: continue
            if not h2[x]>0:
                assert (nodes0[x][1]*nodes0[x][2]-nodes0[x][0]**2)%f==0; continue
            assert ur[x].rad()<1e-30*(1+abs(ur[x])) and sr[x].rad()<1e-30*(1+abs(sr[x])); K.append(x)
        n=len(K); U=np.array([um[x] for x in K],dtype=np.int64); S=np.array([sm[x] for x in K],dtype=np.int64)
        uf=np.array([float(ur[x]) for x in K]); sf=np.array([float(sr[x]) for x in K]); hf=np.array([float(h2[x].sqrt()) for x in K])
        au=abs(uf); mag=sf[:,None]+sf[None,:]+2*au[:,None]*au[None,:]+2*(au[:,None]+au[None,:])*2+8   # all terms of w below in absolute value
        pm=[evm(q,a,p) for q in P]; pf=[float(ev(q,r)) for q in P]
        dm=[(S-(2*q*U)%p+q*q)%p for q in pm]
        Hm=(S-U*U%p)%p
        Bm=(S[:,None]+S[None,:]-2*(U[:,None]*U[None,:]%p))%p; Bf=sf[:,None]+sf[None,:]-2*uf[:,None]*uf[None,:]
        HHm=4*(Hm[:,None]*Hm[None,:]%p)%p; hh=2*hf[:,None]*hf[None,:]
        ok=[np.ones((n,n),bool),np.ones((n,n),bool)]
        for i,j in itertools.combinations(range(len(P)),2):
            gm=(pm[i]-pm[j])**2%p; gf=(pf[i]-pf[j])**2
            ai,aj=dm[i],dm[j]
            one_=(ai==aj)|(ai==gm)|(aj==gm)
            base=one_[:,None]|one_[None,:]|(ai[:,None]==ai[None,:])|(aj[:,None]==aj[None,:])|(ai[:,None]==aj[None,:])|(aj[:,None]==ai[None,:])
            fi=sf-2*pf[i]*uf+pf[i]**2; fj=sf-2*pf[j]*uf+pf[j]**2
            o=[base.copy(),base.copy()]
            for Rm,Rf in((ai[:,None],fi[:,None]),(ai[None,:],fi[None,:]),(aj[:,None],fj[:,None]),(aj[None,:],fj[None,:]),(gm,gf)):
                e=(Bm-Rm)%p; z=(e*e%p==HHm)
                w=Bf-Rf                    # = +-hh ; same side (0): F=B-hh ; opposite(1): F=B+hh
                tol=1e-9*mag               # far above the rounding error of w, about 1e-15*mag
                o[0]|=z&(w>-tol) ; o[1]|=z&(w<tol)
            ok[0]&=o[0]; ok[1]&=o[1]
        g=nx.Graph(); g.add_nodes_from(range(2*n))
        for x in range(n):
            g.add_edge(x,x+n)
            for y in range(x):
                if ok[0][x,y]: g.add_edge(x,y); g.add_edge(x+n,y+n)
                if ok[1][x,y]: g.add_edge(x,y+n); g.add_edge(x+n,y)
        c=max(map(len,nx.find_cliques(g))) if n else 0
        if c>best.get('m',(0,))[0]: best['m']=(c,k,float(r),n)
        out.append((r.str(30),c,2*n,g.number_of_edges()))
        best.setdefault('h',{}); best['h'][c]=best['h'].get(c,0)+1
print('special roots',tot,'max clique',best['m'],'histogram',best['h'])
