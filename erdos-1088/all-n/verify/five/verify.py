# Exact (integer) check of the certificate cert_a.json for Section 5 of the proof.
# Inputs: models.txt (models.cpp), lin.txt, linkinds.txt, repeat.txt (lin.cpp), the certificate.
# value(H) = lam*b3/20 + mu*b4/15 - sum <L L^T, M_H> - sum nu_g ( t_g*P(g) - P(g and x bad) );  m = min over all H.
# m > 0 gives (lam/m) i + (mu/m) d >= 1.   Usage: python3 verify.py cert_a.json
import json,sys,hashlib
from fractions import Fraction as F
def need(c,msg):
    if not c: print("REFUSED:",msg); sys.exit(1)
def ints(x): return all(type(v) is int for v in x)
def rows(name): return open(name).read().split('\n')[:-1]
CIRCLE=22; MODELS=7420
C=json.load(open(sys.argv[1])); S=2**16; G={}
need(ints([C['lam'],C['mu'],C['t2_1000'],C['t3_1000']]) and C['lam']>=0 and C['mu']>=0 and C['t2_1000']>=0 and C['t3_1000']>=0,"multipliers")
for key,L in C['L'].items():
    k,t=map(int,key.split(',')); n=len(L); need(n>0 and all(ints(r) and len(r)==len(L[0]) for r in L),"square factor")
    G[k,t]=[[sum(a*b for a,b in zip(L[i],L[j])) for j in range(n)] for i in range(n)]
kind=[int(l) for l in rows('linkinds.txt')]; rep=[int(l) for l in rows('repeat.txt')]; T={2:C['t2_1000'],3:C['t3_1000']}
need(len(kind)==len(rep)==348,"number of linear flags")
need(ints([x for r in C['nu'] for x in r]) and len({g for g,_ in C['nu']})==len(C['nu']),"nu"); nu=dict(map(tuple,C['nu']))
need(all(v>=0 and 0<=g<348 for g,v in nu.items()),"nu sign or index"); need(not any(rep[g] for g in nu),"pair flag that may be a repeated point")
for name,h in (('models.txt','ab5e8f61cff843ee9e55a73addfc644bdc7d938b6a00bafd5a600c4ce4759db0'),('lin.txt','478130c854226dbf260f0bdd1414dc6936b428b7b081caf39090da15bbcec1d1'),
               ('repeat.txt','b9d08178a1614434b389873e71901c4249121efeec530cda04552f291251a8b5'),('linkinds.txt','85ae53c06cba3a4ca41adf3f48dc9125017272feb62220469559540d163db804')):
    need(hashlib.sha256(open(name,'rb').read()).hexdigest()==h,name+" is not the file that models.cpp and lin.cpp write")
mod=rows('models.txt'); lin=rows('lin.txt')
need(mod[0]=='%d'%MODELS and len(mod)==MODELS+1 and len(lin)==MODELS,"number of models")
mult={0:36,1:4,2:1}; best=None
for p,l in zip(mod[1:],lin):
    a=list(map(int,p.split())); e=list(map(int,l.split())); need(len(a)==3+5*a[2] and len(e)==1+3*e[0],"row length")
    v=1000*S*(36*C['lam']*a[0]+48*C['mu']*a[1])
    for q in range(a[2]):
        k,t,x,y,c=a[3+5*q:8+5*q]; need(0<=x<len(G[k,t]) and 0<=y<len(G[k,t]),"flag index"); v-=1000*mult[k]*c*(1 if x==y else 2)*G[k,t][x][y]
    for q in range(e[0]):
        g,u,w=e[1+3*q:4+3*q]
        if g in nu: v-=S*12*nu[g]*(T[kind[g]]*u-1000*w)
    best=v if best is None else min(best,v)
m=F(best,720*1000*S*S); need(m>0,"minimum is not positive")
lam=F(C['lam'],S)/m; mu=F(C['mu'],S)/m
print("models",MODELS,"minimum %.9f"%m,"lambda %.5f mu %.5f t2 %d/1000 t3 %d/1000"%(lam,mu,*T.values()))
def excluded(N,b):   # no set of N points with at most b on every line
    i=F(3*N-2+3*b*(N-1),N*N); d=F(3*(N-1)*(N*(b+1)-2-4*b),N**3)
    return 1000*(b+2*(CIRCLE-1)+2+0)<=T[2]*N and 1000*3*CIRCLE<=T[3]*N and lam*i+mu*d<1
for b in (7,11): print("at most",b,"points on a line: smallest excluded N =",next(N for N in range(10,2000) if excluded(N,b)))
need(excluded(210,7),"N = 210"); print("CLOSED: no set of 210 points with at most 7 on a line")
