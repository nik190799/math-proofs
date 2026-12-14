# Group laws: every Z with occupancy vector k (|Z ∩ G_j| = k_j over the point groups G_j) gets integer mass c_k.
# Then Pr[S ⊆ Z] = sum_k c_k * prod_j C(g_j-s_j, k_j-s_j) / sum_k c_k * prod_j C(g_j,k_j), and similarly for S ∩ Z = ∅.
import itertools, numpy as np
from math import comb
from collections import Counter
M=16
CT=np.zeros((20,20),dtype=np.int64)
for n in range(17):
    for k in range(n+1): CT[n,k]=comb(n,k)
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
    """integer arrays: IN[r,c], OUT[r,c] numerators; DEN[c] = class size. rows = S-types (vecs(gs,4))."""
    St=np.array(vecs(gs,4),dtype=np.int64); Kt=np.array(K,dtype=np.int64); g=np.array(gs,dtype=np.int64)
    s=St[:,None,:]; k=Kt[None,:,:]
    gi=np.broadcast_to(g[None,None,:],(len(St),len(K),len(gs)))
    a=gi-s; b=k-s; ok=(b>=0)&(b<=a)
    IN=np.where(ok,CT[np.clip(a,0,19),np.clip(b,0,19)],0).prod(2)
    b2=np.broadcast_to(k,a.shape); ok2=b2<=a
    OUT=np.where(ok2,CT[np.clip(a,0,19),np.clip(b2,0,19)],0).prod(2)
    DEN=CT[g[None,:],Kt].prod(1)
    return St,IN,OUT,DEN
def exact_value(IN,OUT,DEN,c,nout=19):
    """exact: returns (num, den) with p = num/den; check nout*num < den."""
    c=np.array(c,dtype=object)
    INo=IN.astype(object); OUTo=OUT.astype(object)
    num=max(max(INo.dot(c)),max(OUTo.dot(c))); den=int(DEN.astype(object).dot(c))
    return int(num),den
