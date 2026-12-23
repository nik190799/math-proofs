# certified: for every (a,b) off a=2b,a=3b : N <= sum weights of curves possibly vanishing on box + isolated systems possibly alive
import pickle,time,sys,itertools
import numpy as np
from fractions import Fraction as Fr
from math import comb
from systems import *
from weights import parse,spec
W,iso=pickle.load(open('weights.pkl','rb')); 
TARGET=int(sys.argv[1]) if len(sys.argv)>1 else 26
DROP=len(sys.argv)>2
curves=[g for g in W if W[g]>0]
isoL=[]
for q,key,rest in iso:
    r=[[f for f in P if f not in spec] for P in rest]
    if all(r): isoL.append((q,key,r))
facs=sorted(set(curves)|{f for _,_,r in isoL for P in r for f in P})
idx={f:i for i,f in enumerate(facs)}
def bern(st):
    p=parse(st); d={}
    for (i,j),c in p.to_dict().items(): d[(i+j,j)]=d.get((i+j,j),0)+int(c)   # s^(i+j) r^j
    m=min(k[0] for k in d); d={(i-m,j):c for (i,j),c in d.items()}
    n=max(k[0] for k in d); k_=max(k[1] for k in d)
    A=[[Fr(0)]*(k_+1) for _ in range(n+1)]
    for (i,j),c in d.items(): A[i][j]+=c
    # power->bernstein on [0,1]
    def conv(v):
        N=len(v)-1
        return [sum(Fr(comb(b,i),comb(N,i))*v[i] for i in range(b+1)) for b in range(N+1)]
    A=[conv(r) for r in A]; A=list(map(list,zip(*A))); A=[conv(r) for r in A]; A=list(map(list,zip(*A)))
    M=max(abs(x) for r in A for x in r)
    return np.array([[float(x/M) for x in r] for r in A])
def split(B,ax):
    B=np.moveaxis(B,ax,0); n=B.shape[0]; L=np.empty_like(B); R=np.empty_like(B); C=B.copy()
    for k in range(n):
        L[k]=C[0]; R[n-1-k]=C[-1]; C=(C[1:]+C[:-1])*0.5
    return np.moveaxis(L,0,ax),np.moveaxis(R,0,ax)
def setup():
    wt={idx[g]:W[g] for g in curves}
    IS=[(q,frozenset(c[4] for c in rows(q)),[[idx[f] for f in P] for P in r]) for q,_,r in isoL]
    trip=[[t for t in itertools.combinations(sorted(cs,key=str),3) if sum(c[0]=='B' for c in t)==0 or len({x for c in t for x in (c[1:] if c[0]=='B' else (c[1],))})>2] for _,cs,_ in IS]
    return wt,IS,trip
def count_(al,ids,wt,IS,trip):
    w=sum(wt.get(i,0) for i in al)
    live=[k for k in ids if all(any(f in al for f in P) for P in IS[k][2])]
    par={}
    def fd(x):
        while par.setdefault(x,x)!=x:x=par[x]
        return x
    for k in live:
        for t in trip[k]: par[fd(('t',t))]=fd(k)
    return w+len({fd(k) for k in live}),w,live
if __name__=='__main__':
    t0=time.time()
    B0={i:bern(f) for i,f in enumerate(facs)}
    alive={i:b for i,b in B0.items() if b.min()<=1e-11 and b.max()>=-1e-11}
    print(len(facs),'factors, max degree',max(b.shape for b in B0.values()),'alive at start',len(alive),round(time.time()-t0),flush=True)
    wt,IS,trip=setup(); count=lambda a,i:count_(a,i,wt,IS,trip)
    stack=[(0.,1.,0.,1.,alive,list(range(len(IS))))]; nb=0; best=0; bad=[]; maxdep=0; hist={}
    while stack:
        s0,s1,r0,r1,al,ids=stack.pop(); nb+=1
        c,w,live=count(al,ids)
        if c<=TARGET: best=max(best,c); continue
        if s1-s0<2**-22 or (r1-r0)<2**-22: bad.append((c,w,s0,r0,s1-s0,r1-r0)); continue
        ax=0 if s1-s0>=r1-r0 else 1
        A1={};A2_={}
        for i,b in al.items():
            L,R=split(b,ax)
            if L.min()<=1e-11 and L.max()>=-1e-11:A1[i]=L
            if R.min()<=1e-11 and R.max()>=-1e-11:A2_[i]=R
        if ax==0: m=(s0+s1)/2; stack+=[(s0,m,r0,r1,A1,live),(m,s1,r0,r1,A2_,live)]
        else: m=(r0+r1)/2; stack+=[(s0,s1,r0,m,A1,live),(s0,s1,m,r1,A2_,live)]
        if nb%5000==0: print(nb,len(stack),len(bad),s0,r0,s1-s0,round(time.time()-t0),flush=True)
        if len(bad)>200: print('too many bad');break
    print('TARGET',TARGET,'boxes',nb,'max accepted',best,'bad',len(bad),round(time.time()-t0),'s')
    assert stack==[]
    near=lambda b:max(abs(b[2]*3**.5-1),abs((b[2]+b[4])*3**.5-1))<1/1024 and (b[3]+b[5]<1/1024 or b[3]>1-1/1024)
    print('undecided boxes inside the neighbourhoods treated by corner.py:',sum(map(near,bad)),'of',len(bad)); assert all(map(near,bad))
