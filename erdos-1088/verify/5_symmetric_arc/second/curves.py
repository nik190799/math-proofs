import pickle,time,itertools
from systems import *
from math import gcd
sy=pickle.load(open('sys.pkl','rb'))
def fac(p):
    c,L=p.factor(); return [q for q,e in L]
def solve(R):
    a,b,c=R
    D=det3(a,b,c)
    col=lambda k:[tuple(r[3] if m==k else r[m] for m in range(3)) for r in R]
    N=[det3(*col(k)) for k in range(3)]
    g=D
    for n in N: g=g.gcd(n)
    return tuple((v/g if False else divmod(v,g)[0]) for v in [D]+N)
def pdet(a,b): return a
memo={}
def base(R):
    key=tuple(r[4] for r in R)
    if key not in memo:
        D,Nu,Nx,Ny=solve(R); res=Nu*D-D*D-Nx*Nx-Ny*Ny
        memo[key]=(D,Nu,Nx,Ny,None if res==0 else frozenset(map(str,fac(res))))
    return key,memo[key]
polys={}  # str -> poly
out=[];t0=time.time()
for n,q in enumerate(sy):
    R=rows(q)
    # base: prefer three independent (non zero det)
    Rs=sorted(R,key=lambda r:(r[4][0]=='C'))
    ok=None
    for tr in itertools.combinations(R,3):
        if det3(*tr)!=0:
            ok=tr;break
    if ok is None: print('RANK<3',q); continue
    key,(D,Nu,Nx,Ny,F)=base(ok)
    P_=[] # list of factor sets, all must vanish
    if F is not None: P_.append(F)
    for r in R:
        if any(r is o for o in ok): continue
        e=r[0]*Nu+r[1]*Nx+r[2]*Ny-r[3]*D
        if e!=0: P_.append(frozenset(map(str,fac(e))))
    out.append((q,key,P_))
    if n%200==0: print(n,len(memo),round(time.time()-t0),flush=True)
pickle.dump((out,{k:tuple(None if v is None else (str(v) if i<4 else v) for i,v in enumerate(w)) for k,w in memo.items()}),open('curves.pkl','wb'))
ident=[o for o in out if not o[2]]
print('identically solvable systems',len(ident))
for q,key,_ in ident:
    D,Nu,Nx,Ny,_=memo[key]
    print(q,'axis' if Ny==0 else '', 'circle' if Nu==2*D else '', 'O' if Nx==0 and Ny==0 else '')
fs=set().union(*[f for o in out for f in o[2]]); print('factors',len(fs), 'max len',max(map(len,fs)))
