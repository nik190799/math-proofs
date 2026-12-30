# Exact (integer) check of the certificate cert.json (Section 5.5).   Usage: python3 certificate.py cert.json      (reads models.txt, written by models.cpp)
# value(H) = lam*b3/20 + mu*b4/15 - sum <L L^T, M_H>;  m = min over all models H.  m > 0 gives (lam/m) i + (mu/m) d >= 1.
import json,sys,hashlib
from fractions import Fraction as F
def need(c,msg):
    if not c: print("NOT CLOSED:",msg); sys.exit(1)
def ints(x): return all(type(v) is int for v in x)
MODELS=7420; LAM,MU=F(48703,10000),F(40025,10000)     # the coefficients used in the text and in final_inequality.py
C=json.load(open(sys.argv[1])); S=2**16; G={}
need(set(C)=={'lam','mu','L'} and ints([C['lam'],C['mu']]) and C['lam']>=0 and C['mu']>=0,"multipliers")
for key,L in C['L'].items():
    k,t=map(int,key.split(',')); n=len(L); need(n>0 and all(ints(r) and len(r)==len(L[0]) for r in L),"square factor")
    G[k,t]=[[sum(a*b for a,b in zip(L[i],L[j])) for j in range(n)] for i in range(n)]
data=open('models.txt','rb').read()
need(hashlib.sha256(data).hexdigest()=='ab5e8f61cff843ee9e55a73addfc644bdc7d938b6a00bafd5a600c4ce4759db0',"models.txt is not the file that models.cpp writes")
mod=data.decode().split('\n')[:-1]; need(mod[0]=='%d'%MODELS and len(mod)==MODELS+1,"number of models")
mult={0:36,1:4,2:1}; best=None      # 720/(number of ways to split the six points for this type)
for p in mod[1:]:
    a=list(map(int,p.split())); need(len(a)==3+5*a[2],"row length"); v=S*(36*C['lam']*a[0]+48*C['mu']*a[1])
    for q in range(a[2]):
        k,t,x,y,c=a[3+5*q:8+5*q]; need(0<=x<len(G[k,t]) and 0<=y<len(G[k,t]),"index of a structure"); v-=mult[k]*c*(1 if x==y else 2)*G[k,t][x][y]
    best=v if best is None else min(best,v)
m=F(best,720*S*S); need(m>0,"minimum is not positive"); lam=F(C['lam'],S)/m; mu=F(C['mu'],S)/m
print("models",MODELS,"minimum %.9f"%m,"lambda/m %.6f mu/m %.6f"%(lam,mu)); need(lam<=LAM and mu<=MU,"coefficients")
print("CLOSED: 4.8703 i + 4.0025 d >= 1")
