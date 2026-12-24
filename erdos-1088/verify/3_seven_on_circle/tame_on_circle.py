# All tame n-point subsets of a circle, n = 4, 5, ..., up to rotation and reflection, as maximal affine subspaces in the space of the arcs (fractions of a turn).
# Four points with the arcs a,b,c,d in cyclic order repeat a chord iff two arcs are equal or one arc is the sum of the next two or of the previous two.
# Exact arithmetic in Q. usage: tame_on_circle.py NMAX
import itertools as it, sys
from fractions import Fraction as F
def quad_eqs(a,b,c,d):  # vectors
    g=[a,b,c,d]; E=[]
    for i,j in it.combinations(range(4),2): E.append([x-y for x,y in zip(g[i],g[j])])
    for i in range(4):
        E.append([x-y-z for x,y,z in zip(g[i],g[(i+1)%4],g[(i+2)%4])]); E.append([x-y-z for x,y,z in zip(g[i],g[(i-1)%4],g[(i-2)%4])])
    return E
# a flat: list of k affine forms (gap_i = c0 + c1 u1 + .. + cd ud), d free parameters
def subst(G,e):  # impose form e = 0; None if impossible, G if identical
    p=next((j for j in range(len(e)-1,0,-1) if e[j]),None)
    if p is None: return G if e[0]==0 else None
    o=[]
    for g in G:
        f=g[p]/e[p]; o.append([x-f*y for j,(x,y) in enumerate(zip(g,e)) if j!=p])
    return o
def canon(G):   # reparametrise: reduced column echelon form
    d=len(G[0])-1; M=[list(r) for r in G]; col=1
    for r in range(len(M)):
        p=next((c for c in range(col,d+1) if M[r][c]),None)
        if p is None: continue
        for R in M: R[col],R[p]=R[p],R[col]
        v=M[r][col]
        for R in M: R[col]/=v
        for c in range(d+1):
            if c!=col and M[r][c]:
                v=M[r][c]
                for R in M: R[c]-=v*R[col]
        col+=1
        if col>d: break
    assert col==d+1
    return tuple(tuple(r) for r in M)
def positive(G): # is there a point with all gaps > 0 ? vertices of {gaps>=0}
    d=len(G[0])-1
    if d==0: return all(g[0]>0 for g in G)
    V=[]
    for S in it.combinations(G,d):
        A=[list(s[1:])+[-s[0]] for s in S]; ok=True
        for c in range(d):
            p=next((r for r in range(c,d) if A[r][c]),None)
            if p is None: ok=False;break
            A[c],A[p]=A[p],A[c]; v=A[c][c]; A[c]=[x/v for x in A[c]]
            for r in range(d):
                if r!=c and A[r][c]: v=A[r][c]; A[r]=[x-v*y for x,y in zip(A[r],A[c])]
        if not ok: continue
        x=[1]+[A[r][d] for r in range(d)]; w=[sum(a*b for a,b in zip(g,x)) for g in G]
        if min(w)>=0: V.append(w)
    return bool(V) and all(sum(v[i] for v in V)>0 for i in range(len(G)))
def norm(G):
    k=len(G); return min(canon([ (G[(i+j)%k] if s>0 else G[(i-j)%k]) for j in range(k)]) for i in range(k) for s in(1,-1))
def quads(G,new):  # 4-subsets of the k points containing point index new (points between gaps: point i is before gap i)
    k=len(G); d=len(G[0])
    for S in it.combinations([i for i in range(k) if i!=new],3):
        T=sorted(S+(new,)); yield [[sum(G[i%k][c] for i in range(T[j],T[(j+1)%4]+(k if j==3 else 0))) for c in range(d)] for j in range(4)]
memo=set()
def solve(G,new,out):
    G=[list(g) for g in canon(G)]; key=(tuple(map(tuple,G)),new)
    if key in memo: return
    memo.add(key)
    best=None
    for q in quads(G,new):
        L=[];idn=False
        for e in quad_eqs(*q):
            if not any(e): idn=True;break
            H=subst(G,e)
            if H is not None and positive(H): L.append(H)
        if idn: continue
        if best is None or len(L)<len(best): best=L
        if not best: return
    if best is None: out.add(norm(G)); return
    for H in best: solve(H,new,out)
def extend(fl):
    out=set()
    for G in fl:
        k=len(G); d=len(G[0])
        for i in range(k): # split gap i: new variable x: x, gap-x ; new point has index i+1
            H=[list(g)+[F(0)] for g in G]; H[i:i+1]=[[F(0)]*d+[F(1)],[*G[i],F(-1)]]
            if not positive(H): continue
            memo.clear(); solve(H,i+1,out)
    return out
def inside(A,B): # flat A contained in B (some rotation/reflection)?
    k=len(A); da,db=len(A[0])-1,len(B[0])-1
    pts=[[g[0]+(g[j] if j else 0) for g in A] for j in range(da+1)]
    for i in range(k):
        for s in (1,-1):
            ok=True
            for p in pts:
                P=[p[(i+s*j)%k] for j in range(k)]; G=[list(b) for b in B]
                M=[[*g[1:],x-g[0]] for g,x in zip(G,P)]; r=0
                for c in range(db):
                    q=next((t for t in range(r,k) if M[t][c]),None)
                    if q is None: continue
                    M[r],M[q]=M[q],M[r]
                    for t in range(r+1,k):
                        if M[t][c]: v=M[t][c]/M[r][c]; M[t]=[x-v*y for x,y in zip(M[t],M[r])]
                    r+=1
                if any(M[t][db] for t in range(r,k)): ok=False;break
            if ok: return True
    return False
def maximal(fl):
    fl=sorted(fl,key=lambda G:-len(G[0])); o=[]
    for G in fl:
        if not any(inside(G,B) for B in o): o.append(G)
    return o
if __name__=='__main__':
    x,y,z=[[F(int(i==j)) for j in range(4)] for i in (1,2,3)]; G=[x,y,z,[F(1),F(-1),F(-1),F(-1)]]
    fl=set()
    for e in quad_eqs(*G):
        H=subst(G,e)
        if H and positive(H): fl.add(norm(H))
    k=4
    while fl:
        fl=maximal(fl); dims=[len(G[0])-1 for G in fl]; print('n',k,'maximal flats by dimension',{d:dims.count(d) for d in sorted(set(dims))},flush=True)
        if k>=7:
            for G in fl:
                if len(G[0])==1: D=1; 
                print('   ',[' '.join(str(c) for c in g) for g in G])
        if k==int(sys.argv[1]): break
        fl=extend(fl); k+=1
