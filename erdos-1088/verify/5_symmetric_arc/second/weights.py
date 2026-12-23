import pickle,time
from systems import *
if True: out,memo=pickle.load(open('curves.pkl','rb'))
pz={}
env={'s':S,'t':T}
import re
def parse(st):
    if st not in pz:
        pz[st]=eval(re.sub(r'(?<![\w^])(\d+)',r'\1',st).replace('^','**'),{'s':S,'t':T}) 
        if isinstance(pz[st],int): pz[st]=ctx.constant(pz[st])
    return pz[st]
def div(p,G): return divmod(p,G)[1]==0 if False else (p==0 or p.gcd(G)==G or p.gcd(G)==-G)
A2=S*(1-T*T)-2*T; A3=S*(1-3*T*T)-(3*T-T**3)
curves={}; iso=[]
for q,key,Ps in out:
    if not Ps: continue
    com=frozenset.intersection(*Ps)
    for g in com: curves.setdefault(g,[]).append((q,key))
    # remaining isolated: remove common factors
    rest=[P-com for P in Ps]
    if len(Ps)>1 and all(rest): iso.append((q,key,rest))
W={};t0=time.time(); info={}
def norm(p): return p if p.leading_coefficient()>0 else -p
spec={str(A2),str(-A2),str(A3),str(-A3)}
for g,L in curves.items():
    if g in spec: W[g]=-1; continue
    G=parse(g); reps=[]; c=ax=0; seen=set()
    for q,key in L:
        if key in seen: continue
        seen.add(key)
        D,Nu,Nx,Ny=map(parse,memo[key][:4])
        if div(D,G): info.setdefault(g,[]).append('D=0'); continue
        if div(Ny,G): ax+=1; continue
        if div(Nu-2*D,G): c+=1; continue
        for (D1,X1,Y1) in reps:
            if div(Nx*D1-X1*D,G) and div(Ny*D1-Y1*D,G): break
        else: reps.append((D,Nx,Ny))
    W[g]=len(reps); info.setdefault(g,[]).append((len(L),ax,c))
print(len(curves),'curves with systems;',len(iso),'isolated-capable systems;',round(time.time()-t0),'s')
print('spec present',[g for g in W if W[g]==-1])
from collections import Counter
print('weights',Counter(W.values()))
print('D=0 curves',[ (g[:60],W[g]) for g in info if 'D=0' in info[g]])
pickle.dump((W,[(q,key,r) for q,key,r in iso]),open('weights.pkl','wb'))
