# Census + group laws at |U| = M (default 15). Adapted from census18/census.py, grouplaw.py (M parametrised, sizes free).
import itertools, numpy as np
from math import comb
from collections import Counter
M=15
CT=np.zeros((20,20),dtype=np.int64)
for a in range(20):
    for b in range(a+1): CT[a,b]=comb(a,b)
# ---------- census: columns = sets of size 3 (or 2 for pair columns); point types = bitmask of columns containing it
def apply(types,p):
    return tuple(sorted(sum(1<<p[c] for c in range(len(p)) if (t>>c)&1) for t in types))
def fam_perms(fam,k):
    groups={}
    for c in range(k): groups.setdefault(fam[c],[]).append(c)
    gl=list(groups.values()); out=[]
    for prod in itertools.product(*[itertools.permutations(g) for g in gl]):
        p=[0]*k
        for g,pg in zip(gl,prod):
            for a,b in zip(g,pg): p[a]=b
        out.append(p)
    return out
def extend(types,c,size):
    cnt=sorted(Counter(types).items()); res=[]
    def rec(i,left,chosen):
        if i==len(cnt):
            if len(types)+left>M: return
            new=[]
            for (ty,n),k in zip(cnt,chosen): new+=[ty|(1<<c)]*k+[ty]*(n-k)
            new+=[1<<c]*left
            res.append(tuple(sorted(new))); return
        ty,n=cnt[i]
        for k in range(0,min(n,left)+1): rec(i+1,left-k,chosen+[k])
    rec(0,size,[]); return res
def distinct_ok(types,fam,c,sizes):
    for d in range(c):
        if fam[d]==fam[c] and sizes[d]==sizes[c]:
            if sum(1 for t in types if (t>>c)&1 and (t>>d)&1)==sizes[c]: return False
    return True
def census(fam,sizes,final_perms,filt=None):
    ncol=len(fam); states={()}
    for c in range(ncol):
        perms=fam_perms(fam,c+1); new=set()
        for s in states:
            for e in extend(s,c,sizes[c]):
                if not distinct_ok(e,fam,c,sizes): continue
                new.add(min(apply(e,p) for p in perms))
        states=new
    out={min(apply(s,p) for p in final_perms) for s in states}
    if filt: out={s for s in out if filt(s)}
    return sorted(out)
# ---------- group laws
def groups(types):
    c=sorted(Counter(types).items()); gt=[t for t,_ in c]; gs=[n for _,n in c]
    if len(types)<M: gt.append(0); gs.append(M-len(types))
    return gt,gs
def valid(k,gt,gs,hitcols,nccols):
    for c in hitcols:
        if not any(k[j]>0 for j in range(len(gt)) if (gt[j]>>c)&1): return False
    for c in nccols:
        if all(k[j]==gs[j] for j in range(len(gt)) if (gt[j]>>c)&1): return False
    return True
def vecs(gs,total):
    out=[]
    def rec(j,left,cur):
        if j==len(gs):
            if left==0: out.append(tuple(cur))
            return
        rest=sum(gs[j+1:])
        for k in range(max(0,left-rest),min(gs[j],left)+1): rec(j+1,left-k,cur+[k])
    rec(0,total,[]); return out
def matrices(gs,K):
    St=np.array(vecs(gs,4),dtype=np.int64); Kt=np.array(K,dtype=np.int64); g=np.array(gs,dtype=np.int64)
    s=St[:,None,:]; k=Kt[None,:,:]
    gi=np.broadcast_to(g[None,None,:],(len(St),len(K),len(gs)))
    a=gi-s; b=k-s; ok=(b>=0)&(b<=a)
    IN=np.where(ok,CT[np.clip(a,0,19),np.clip(b,0,19)],0).prod(2)
    b2=np.broadcast_to(k,a.shape); ok2=b2<=a
    OUT=np.where(ok2,CT[np.clip(a,0,19),np.clip(b2,0,19)],0).prod(2)
    DEN=CT[g[None,:],Kt].prod(1)
    return St,IN,OUT,DEN
def exact_value(IN,OUT,DEN,c):
    c=np.array(c,dtype=object)
    INo=IN.astype(object); OUTo=OUT.astype(object)
    pin=max(INo.dot(c)); pout=max(OUTo.dot(c)); den=int(DEN.astype(object).dot(c))
    return int(pin),int(pout),den
