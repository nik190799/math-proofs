# Refutation of a model by the angles at z.  For pairs with one point in class A and one in class B (A = B allowed) equal length means equal
# absolute difference of the two angles, so the model gives linear equations, strict inequalities and "not equal" conditions with rational
# coefficients.  A refutation is an exact rational certificate (Farkas) or an exact rank computation; the LP solver only proposes the support.
# The equalities and order relations used in it form a lemma, which is moved to all places where the same classes occur.
import itertools as it
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from flint import fmpq_mat, fmpq
def rank(rows):
    return fmpq_mat(len(rows),len(rows[0]),[fmpq(x) for r in rows for x in r]).rank() if rows else 0
class Pat:
    def __init__(s,enc,model):
        s.enc=enc; M=set(x for x in model if x>0); n=enc.n
        m=len(enc.pairs); s.c=list(range(m))
        for i in range(m):
            for j in range(i):
                if enc.ev[j,i] in M: s.c[i]=s.c[j]; break
        s.lt={(p,q) for p,q in it.permutations(range(n),2) if enc.lt[p,q] in M}
    def L(s,a,b): return s.c[s.enc.pid[a,b]]
def linsys(P):
    """equations [(row,lits)], ineqs [(row,lits)] (row.theta>0), diseq [(row,lits)]"""
    e=P.enc; n=e.n; cl=e.cl; eqs=[]; ine=[]; dis=[]
    def d(p,q):  # theta_q-theta_p >=0 form
        r=[0]*n
        if (p,q) in P.lt: r[q]+=1; r[p]-=1; return r,[('l',p,q,1)]
        if (q,p) in P.lt: r[p]+=1; r[q]-=1; return r,[('l',q,p,1)]
        r[q]+=1; r[p]-=1; return r,[('l',p,q,0),('l',q,p,0)]
    for p,q in it.combinations(range(n),2):
        r,l=d(p,q)
        if len(l)==1: ine.append((r,l))
        else: eqs.append((r,l))
    for (a,b),(c,f) in it.combinations(e.pairs,2):
        if sorted((cl[a],cl[b]))!=sorted((cl[c],cl[f])): continue
        r1,l1=d(a,b); r2,l2=d(c,f); r=[x-y for x,y in zip(r1,r2)]
        if P.L(a,b)==P.L(c,f): eqs.append((r,l1+l2+[('e',a,b,c,f,1)]))
        else: dis.append((r,l1+l2+[('e',a,b,c,f,0)]))
    return eqs,ine,dis
def refute(P):
    eqs,ine,dis=linsys(P); n=P.enc.n
    # Farkas: sum y_i eq_i + sum w_j ine_j =0, w>=0, sum w=1
    A=np.array([[r[k] for r,_ in eqs]+[r[k] for r,_ in ine] for k in range(n)]+[[0]*len(eqs)+[1]*len(ine)],float)
    b=np.zeros(n+1); b[n]=1; ne=len(eqs)
    # y is split into positive and negative part; the cost favours short certificates
    k=A.shape[1]
    A2=np.hstack([A[:,:ne],-A[:,:ne],A[:,ne:]])
    cost=np.array([1.0+len(l) for _,l in eqs]*2+[1.0]*len(ine))
    R=linprog(cost,A_eq=A2,b_eq=b,bounds=(0,None),method='highs-ds')
    if R.status==0:
        sup=sorted({(i if i<ne else i-ne) if i<2*ne else ('w',i-2*ne) for i in range(len(R.x)) if R.x[i]>1e-9},key=str)
        rows=[eqs[i] if not isinstance(i,tuple) else ine[i[1]] for i in sup]
        isw=[isinstance(i,tuple) for i in sup]
        # exact: nullspace of transpose
        M=[[Fr(r[0][k]) for r in rows] for k in range(n)]
        v=nullvec(M,len(rows))
        assert v is not None
        w=[x for x,t in zip(v,isw) if t]
        if all(x<=0 for x in w): v=[-x for x in v]; w=[-x for x in w]
        assert all(x>=0 for x in w) and any(x>0 for x in w)
        assert all(sum(v[i]*rows[i][0][k] for i in range(len(rows)))==0 for k in range(n))
        return sorted({l for x,r in zip(v,rows) if x for l in r[1]})
    assert R.status==2,R.status
    # disequality implied by equations
    rows=[r for r,_ in eqs if any(r)]; rk=rank(rows)
    base=[x for x in eqs if any(x[0])]
    for r,l in dis:
        if not any(r) :
            return sorted(set(l))
        if rk and rank(rows+[r])==rk:
            cur=base[:]
            for x in list(cur):
                t=[y for y in cur if y is not x]
                if t and rank([y[0] for y in t])==rank([y[0] for y in t]+[r]): cur=t
            return sorted({q for x in cur for q in x[1]}|set(l))
    return None
def nullvec(M,k):
    M=[r[:] for r in M]; piv=[]; r=0
    for c in range(k):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; t=M[r][c]; M[r]=[x/t for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                t=M[i][c]; M[i]=[x-t*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(k) if c not in piv]
    if len(free)!=1: return None
    v=[Fr(0)]*k; v[free[0]]=Fr(1)
    for i,c in enumerate(piv): v[c]=-M[i][free[0]]
    return v
def images(lits,cl,enc):
    """clauses: images of the lemma under embeddings of its points in enc"""
    pts=sorted({x for l in lits for x in (l[1:3] if l[0]=='l' else l[1:5])})
    groups={}
    for p in pts: groups.setdefault(cl[p],[]).append(p)
    G=list(groups.values()); tgt=[[p for p in range(enc.n) if enc.cl[p]==c] for c in range(len(enc.sizes))]
    out=set()
    for T in it.permutations(range(len(tgt)),len(G)):
        ch=[list(it.combinations(tgt[t],len(g))) for t,g in zip(T,G)]
        for sel in it.product(*ch):
            for rev in(0,1):
                f={}
                for g,s in zip(G,sel):
                    for a,b in zip(g,s[::-1] if rev else s): f[a]=b
                c=[]
                for l in lits:
                    if l[0]=='l':
                        a,b=f[l[1]],f[l[2]]
                        if rev:a,b=b,a
                        v=enc.lt[a,b]
                    else: v=enc.E(*[f[x] for x in l[1:5]])
                    c.append(-v if l[-1] else v)
                out.add(tuple(sorted(c)))
    return out
def syms(enc):
    k=len(enc.sizes); st=[sum(enc.sizes[:i]) for i in range(k)]; out=[]
    for T in it.permutations(range(k)):
        if any(enc.sizes[T[i]]!=enc.sizes[i] for i in range(k)): continue
        for rev in(0,1):
            f=[]
            for i in range(k):
                s=enc.sizes[i]; f+=[st[T[i]]+(s-1-j if rev else j) for j in range(s)]
            out.append(f)
    return out
def canon(P,S):
    n=P.enc.n; best=None
    for f in S:
        g=[0]*n
        for a,b in enumerate(f): g[b]=a   # g: new->old
        d={}; v=[]
        for a,b in P.enc.pairs:
            v.append(d.setdefault(P.L(g[a],g[b]),len(d)))
        v=tuple(v)
        if best is None or v<best: best=v
    return best
def block(P,S,enc):
    out=[]
    for f in S:
        cl=[]
        for (i,(a,b)),(j,(c,d)) in it.combinations(enumerate(enc.pairs),2):
            v=enc.ev[enc.pid[f[a],f[b]],enc.pid[f[c],f[d]]]
            cl.append(-v if P.c[i]==P.c[j] else v)
        out.append(cl)
    return out
