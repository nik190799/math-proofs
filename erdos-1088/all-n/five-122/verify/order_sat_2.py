# Second program for Section 5: separately written; the same clauses as encoding A of order_sat.py up to the names of the variables. lt(p,q) for ordered pairs of intervals, strict weak order; tie = neither smaller. Patterns are read from the text.
# usage: order_sat_2.py M SOLVER [drop NUMBER | norev | none]      drop: without one pattern; norev: without the mirrored patterns; none: without all patterns
import sys,time,itertools as it
from pysat.solvers import Solver
import read_text
def pats(): return dict(read_text.PAT)
def build(m,P,rev=True):
    I=[(i,j) for i in range(m) for j in range(i+1,m)];V={};C=[]
    for p in I:
        for q in I:
            if p!=q: V[p,q]=len(V)+1
    T={}
    for p,q in it.combinations(I,2):
        t=T[p,q]=T[q,p]=len(V)+len(T)//2+1;a,b=V[p,q],V[q,p]
        C+=[[-a,-b],[-t,-a],[-t,-b],[t,a,b]]
        if q[0]<=p[0] and p[1]<=q[1]: C.append([a])
        elif p[0]<=q[0] and q[1]<=p[1]: C.append([b])
    for p,q,r in it.permutations(I,3): C.append([-V[p,r],V[p,q],V[q,r]])
    for S in it.combinations(range(m),5): C.append([T[x] for x in it.combinations(list(it.combinations(S,2)),2)])
    for E in P:
        k=max(max(a+b) for a,b in E)+1
        for S in it.combinations(range(m),k):
            for R in ((S,S[::-1]) if rev else (S,)):       # reversal = reading the same subset backwards
                C.append([-T[tuple(sorted((R[a],R[b]))),tuple(sorted((R[c],R[d])))] for (a,b),(c,d) in E])
    return I,V,T,C
def rainbow(r,m): return [S for S in it.combinations(range(m),5) if len({r[p] for p in it.combinations(S,2)})==10]
def patterns_in(r,m,P):
    o=[]
    for z,E in P.items():
        k=max(max(a+b) for a,b in E)+1
        for S in it.permutations(range(m),k):
            if list(S)!=sorted(S) and list(S)!=sorted(S)[::-1]: continue
            if all(r[tuple(sorted((S[a],S[b])))]==r[tuple(sorted((S[c],S[d])))] for (a,b),(c,d) in E): o.append((z,S))
    return o
if __name__=="__main__":
    m,sv=int(sys.argv[1]),sys.argv[2];mode=sys.argv[3] if len(sys.argv)>3 else '';P=pats();tag=mode
    if mode=='drop': del P[int(sys.argv[4])];tag+=' '+sys.argv[4]
    if mode=='none': P={}
    I,V,T,C=build(m,P.values(),mode!='norev');t=time.time()
    with Solver(name=sv,bootstrap_with=C) as S:
        ok=S.solve();print(m,sv,tag,'patterns',len(P),'clauses',len(C),'SAT' if ok else 'UNSAT','%.1fs'%(time.time()-t),end=' ')
        if ok:
            M=set(x for x in S.get_model() if x>0);r={p:sum(V[q,p] in M for q in I if q!=p) for p in I}   # rank; checked without the clauses
            print('| model: order ok',all((V[p,q] in M)==(r[p]<r[q]) for p,q in V) and all(r[p]<r[q] for p,q in V if q[0]<=p[0] and p[1]<=q[1]),'rainbow 5-sets',len(rainbow(r,m)),'patterns present',len(patterns_in(r,m,P) if m<=11 else []),end='')
            print(' levels',len(set(r.values())),end='')
    print(flush=True)
