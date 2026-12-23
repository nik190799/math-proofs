# Exact list of the special t: roots of all factors of the consistency polynomials.  usage: special.py T0,T1,..
import sys,time,math,pickle
from itertools import combinations
import numpy as np
from flint import fmpz_poly as P
T=[int(x) for x in sys.argv[1].split(',')];L=max(T)
X=P([0,1])
def mono(k): return P([0]*k+[1])
# Laurent row (U-1.. with U=|z|^2): cols U,z,zb,1 ; stored multiplied by q^M
M=2*L+2
def lm(*ts):  # sum c q^e
    v=[0]*(2*M+1)
    for c,e in ts: v[e+M]+=c
    return P(v)
atoms=[];cover=[]
for tri in combinations(range(5),3):
    a,b,c=[T[i] for i in tri];g=(b-a,c-b,c-a)
    if g[0]==g[1]: continue
    s=set()
    for i,j in combinations((a,b,c),2): s.add(('A',i+j))
    for i in (a,b,c):
        for d in g: s.add(('C',i,d))
    cover.append(s)
atoms=sorted(set().union(*cover));idx={a:i for i,a in enumerate(atoms)}
cov=[[idx[a] for a in s if a in idx] for s in cover];n=len(atoms)
def row(a):
    if a[0]=='A': return (P([0]),lm((1,0)),lm((-1,a[1])),P([0]))          # z = q^s zb
    _,i,d=a; return (lm((1,0)),lm((-1,-i)),lm((-1,i)),lm((-1,0),(1,d),(1,-d)))  # U+1-zq^-i-zb q^i=2-q^d-q^-d
R=[row(a) for a in atoms]
def strip(p):
    c=p.coeffs();k=0
    while k<len(c) and c[k]==0:k+=1
    return P(c[k:])
facs=set();seen=set()
def add(p):
    p=strip(p)
    if p.degree()<1: return
    key=tuple(map(int,p.coeffs()))
    if key in seen: return
    seen.add(key)
    for f,_ in p.factor()[1]:
        if f.degree()>=1: facs.add(tuple(map(int,f.coeffs())))
def m2(a,b,i,j): return a[i]*b[j]-a[j]*b[i]
t0=time.time();ident=0;rat={}
nz=0
for i,j in combinations(range(n),2):
    a,b=R[i],R[j];m={(u,v):m2(a,b,u,v) for u,v in combinations(range(4),2)}
    for k in range(j+1,n):
        c=R[k]
        def det(u,v,w): return c[u]*m[v,w]-c[v]*m[u,w]+c[w]*m[u,v]
        D=det(0,1,2)
        # solve A x = -d: U=-det(d,1,2)/D etc
        DU=-det(1,2,3); Dz=det(0,2,3); Dw=-det(0,1,3)
        Q=DU*D-Dz*Dw
        if Q.degree()>=0 and Q!=0: add(Q);nz+=1;continue
        ident+=1
        if D!=0:
            add(D)
            key=None
            for l in range(n):
                r=R[l];res=r[0]*DU+r[1]*Dz+r[2]*Dw+r[3]*D
                if res!=0:add(res)
        else:
            for x in (DU,Dz,Dw):
                if x!=0:add(x)
print(T,'atoms',n,'unequal triples',len(cover),'Q!=0:',nz,'Q==0:',ident,'factors',len(facs),'%.0fs'%(time.time()-t0),flush=True)
# roots on unit circle
sp=set()
for f in facs:
    p=P(list(f));cy=p.is_cyclotomic()
    if cy:
        for k in range(1,cy):
            if math.gcd(k,cy)==1:
                t=2*math.pi*k/cy
                if 2*k*L<cy: sp.add((t,'2pi*%d/%d'%(k,cy)))
    else:
        for r,_ in p.complex_roots():
            z=complex(float(r.real.mid()),float(r.imag.mid())) if hasattr(r.real,'mid') else complex(r)
            if abs(abs(z)-1)<1e-11:
                t=math.atan2(z.imag,z.real)
                if 0<t<math.pi/L+1e-12: sp.add((t,'deg%d'%p.degree()))
sp=sorted(sp);print('special t:',len(sp),'cyclotomic',sum('pi' in s for _,s in sp),flush=True)
pickle.dump((T,atoms,cov,sp),open('sp_%s.pkl'%sys.argv[1],'wb'))
pickle.dump(facs,open('fac_%s.pkl'%sys.argv[1],'wb'))
