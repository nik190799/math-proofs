# own enumeration: 5 points on a circle, arcs a0..a4>0, sum 1; every 4-subset repeats a chord. Exact (Fractions).
from fractions import Fraction as F
from itertools import combinations
import sys,pickle
# forms: vector of 5 coeffs on arcs; chord c_ij=sum a_i..a_{j-1}; equation v.a=0 (homogenised with sum=1)
def chord(i,j):
    return tuple(1 if i<=k<j else 0 for k in range(5))
C={(i,j):chord(i,j) for i,j in combinations(range(5),2)}
def eqs(pairs):
    s=set()
    for p,q in combinations(pairs,2):
        x,y=C[p],C[q]
        for v in (tuple(a-b for a,b in zip(x,y)), tuple(a+b-1 for a,b in zip(x,y))):
            if any(v):
                if all(t>=0 for t in v) or all(t<=0 for t in v): continue
                f=next(t for t in v if t)
                s.add(tuple(t//abs(f)*(1 if f>0 else -1) if abs(f)==1 else t*(1 if f>0 else -1) for t in v))
            else: return None
    return sorted(s)
def add(R,v):
    # R: rref rows (tuple of tuples F), returns new rref or None if v dependent
    v=[F(x) for x in v]
    for r in R:
        p=next(k for k in range(5) if r[k]); 
        if v[p]: c=v[p]; v=[a-c*b for a,b in zip(v,r)]
    if not any(v): return R
    p=next(k for k in range(5) if v[k]); c=v[p]; v=[a/c for a in v]
    N=[]
    for r in R:
        N.append(tuple(a-r[p]*b for a,b in zip(r,v)) if r[p] else r)
    N.append(tuple(v)); N.sort(key=lambda r:next(k for k in range(5) if r[k]))
    return tuple(N)
def bad(R): # quick infeasible
    return any(all(t>=0 for t in r) or all(t<=0 for t in r) for r in R)
def null(R):
    piv=[next(k for k in range(5) if r[k]) for r in R]; fr=[k for k in range(5) if k not in piv]; B=[]
    for f in fr:
        v=[F(0)]*5; v[f]=F(1)
        for r,p in zip(R,piv): v[p]=-r[f]
        B.append(v)
    return B
def verts(R):
    # extreme rays of cone {a>=0, R a=0}, scaled to sum 1, exact
    d=5-len(R); V=set()
    for Z in combinations(range(5),d-1):
        Q=R
        for z in Z: Q=add(Q,tuple(1 if k==z else 0 for k in range(5)))
        if len(Q)!=4: continue
        v=null(Q)[0]
        if all(x<=0 for x in v): v=[-x for x in v]
        if all(x>=0 for x in v): s=sum(v); V.add(tuple(x/s for x in v))
    return sorted(V)
def positive(R):
    V=verts(R)
    return bool(V) and all(any(v[k]>0 for v in V) for k in range(5))
def syms():
    for r in range(5):
        for f in (0,1):
            p=[(r+k)%5 for k in range(5)]
            yield p[::-1] if f else p
SY=list(syms())
def canon(R):
    best=None
    for p in SY:
        Q=()
        for r in R: Q=add(Q,[r[p[k]] for k in range(5)])
        if best is None or Q<best: best=Q
    return best
def contains(R,Q): # flat R contains flat Q (Q implies R)
    return all(add(Q,r)==Q for r in R)
if __name__=="__main__":
    subs=[list(combinations(s,2)) for s in combinations(range(5),4)]
    E4=[eqs(s) for s in subs]; print([len(e) for e in E4])
    st={()}
    for e in E4:
        n=set()
        for R in st:
            if any(add(R,v)==R for v in e): n.add(R); continue
            for v in e:
                Q=add(R,v)
                if len(Q)>4 or bad(Q): continue
                n.add(Q)
        st=n; print(len(st),flush=True)
    st={R for R in st if positive(R)}
    CL={canon(R) for R in st}
    print("feasible flats",len(st),"mod D5",len(CL),{d:sum(5-len(R)-1==d for R in CL) for d in range(4)})
    ALL=st
    mx=[R for R in CL if not any(len(Q)<len(R) and contains(Q,R) for Q in ALL)]
    print("maximal by dim",{d:sum(4-len(R)==d for R in mx) for d in range(4)})
    Eall=eqs(list(C)); print("all chord eqs",len(Eall))
    twod=[R for R in mx if len(R)==2]; one={R for R in mx if len(R)==3}
    L2=set()
    for R in twod:
        for v in Eall:
            Q=add(R,v)
            if len(Q)==3 and positive(Q): L2.add(canon(Q))
    print("lines in F2 with an extra equation",len(L2),"overlap",len(L2&one))
    P=set()
    src={}
    for R in one|L2:
        for v in Eall:
            Q=add(R,v)
            if len(Q)==4 and positive(Q): P.add(canon(Q))
    P0=set()
    for R in one:
        for v in Eall:
            Q=add(R,v)
            if len(Q)==4 and positive(Q): P0.add(canon(Q))
    print("special points: total",len(P),"on the maximal lines",len(P0),"only in F2",len(P-P0))
    pts=sorted(tuple(null(R)[0][k]/sum(null(R)[0]) for k in range(5)) for R in P)
    from math import lcm
    from collections import Counter
    dn=Counter(lcm(*[x.denominator for x in p]) for p in pts); print(sorted(dn.items()))
    pickle.dump(dict(F2=twod,one=sorted(one),L2=sorted(L2-one),pts=pts),open("strata.pkl","wb"))
    for R in sorted(one): print([tuple(map(str,v)) for v in verts(R)])
    print("F2",[[tuple(map(str,v)) for v in verts(R)] for R in twod])
