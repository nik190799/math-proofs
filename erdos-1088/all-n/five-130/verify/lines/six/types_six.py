# All six-point sets on a line without a good five. A set is given by its five gaps g=(g1,...,g5)>0; a distance is a sum of consecutive gaps (15 vectors in {0,1}^5).
# Branching: a cone = a linear subspace intersected with g>=0 is kept as its set of extreme rays (integer vectors with minimal support). If some five points have ten distances that are
# different as linear forms on the cone, every member of the cone without a good five satisfies one of the 45 equalities of two of them: branch over these. The leaves are cones ALL of whose
# members have no good five. Cones without a member with all gaps >0 are dropped. Then the leaves are intersected again and again with all further equalities of two distances.
# Writes six_sets.txt (sets of integers), six_one.txt (types with one free ratio), six_two.txt (types with two free ratios), each up to similarity and order of the points.
import sys,itertools as I
from fractions import Fraction as F
from math import gcd
from collections import Counter,defaultdict
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
D={}
for i,j in I.combinations(range(6),2): D[i,j]=tuple(int(i<=k<j) for k in range(5))
VEC=list(D.values()); ix={v:n for n,v in enumerate(VEC)}
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def prim(v):
    g=gcd(*v); return tuple(x//g for x in v)
def cut(rays,e):                       # extreme rays of the cone intersected with e.g=0; None if it has no member with all gaps >0
    v=[(dot(e,r),r) for r in rays]; new={r for s,r in v if s==0}
    for s,r in v:
        for t,q in v:
            if s>0>t: new.add(prim(tuple(-t*a+s*b for a,b in zip(r,q))))
    if not new or not all(any(r[k] for r in new) for k in range(5)): return None
    sup={r:frozenset(k for k in range(5) if r[k]) for r in new}
    return frozenset(r for r in new if not any(sup[q]<sup[r] for q in new))
EQ={(a,b):tuple(x-y for x,y in zip(VEC[a],VEC[b])) for a,b in I.combinations(range(15),2)}
SUB={m:{Q:[ix[D[p]] for p in I.combinations(Q,2)] for Q in I.combinations(range(6),m)} for m in(4,5)}
def values(C): return [tuple(dot(v,r) for r in sorted(C)) for v in VEC]     # every distance on the rays; two distances agree on the cone if and only if these tuples do
def good(val,m): return [Q for Q,d in SUB[m].items() if len({val[n] for n in d})==len(d)]
def rank(C):
    M=[list(r) for r in C]; rk=0
    for c in range(5):
        p=next((i for i in range(rk,len(M)) if M[i][c]),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for i in range(rk+1,len(M)):
            if M[i][c]: M[i]=[M[rk][c]*x-M[i][c]*y for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk
def leaves():
    start=frozenset(tuple(int(i==k) for i in range(5)) for k in range(5)); seen={start}; todo=[start]; out=set()
    while todo:
        C=todo.pop(); g=good(values(C),5)
        if not g: out.add(C); continue
        for a,b in I.combinations(sorted(SUB[5][g[0]]),2):
            N=cut(C,EQ[a,b])
            if N is not None and N not in seen: seen.add(N); todo.append(N)
    return seen,out
def det(M):
    if len(M)==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
points=lambda r:tuple(sum(r[:k]) for k in range(6))
def config(C):                         # the six points as linear forms in the free parameters
    out=[]
    for r in sorted(C):
        if rank(out+[r])>len(out): out.append(r)
    return list(zip(*[points(r) for r in out]))
def canonical(P):                      # the least coordinate table over all choices of k+1 independent points as origin and basis
    k=len(P[0]); best=None
    for o in I.permutations(range(6),k+1):
        v=[tuple(x-y for x,y in zip(P[i],P[o[0]])) for i in range(6)]; A=[v[i] for i in o[1:]]; d=det(A)
        if d==0: continue
        r=tuple(sorted(tuple(F(det([v[i] if j==t else A[j] for j in range(k)]),d) for t in range(k)) for i in range(6)))
        if best is None or r<best: best=r
    return best
if __name__=='__main__':
    seen,L=leaves(); print('cones',len(seen),'leaves',len(L),'by dimension',dict(Counter(rank(C) for C in L))); need((len(seen),len(L))==(755,573),'number of cones')
    clo=set(L); todo=list(L)
    while todo:
        C=todo.pop(); val=values(C)
        for (a,b),e in EQ.items():
            if val[a]!=val[b]:
                N=cut(C,e)
                if N is not None and N not in clo: clo.add(N); todo.append(N)
    rev=lambda C:frozenset(tuple(reversed(r)) for r in C); dim=defaultdict(set)
    for C in clo: need(not good(values(C),5),'good five'); dim[rank(C)].add(min(C,rev(C),key=sorted))
    n={k:len(v) for k,v in sorted(dim.items())}; print('with all special members, up to reflection:',n); need(n=={1:130,2:244,3:14},'number of cones with special members')
    ng=[points(next(iter(C))) if k==1 else None for k,v in dim.items() for C in v if not good(values(C),4)]; print('without a good four:',ng); need(ng==[(0,1,2,3,4,5)],'sets without a good four')
    sets=sorted(points(next(iter(C))) for C in dim[1])
    with open('six_sets.txt','w') as h: h.write(''.join('%s\n'%' '.join(map(str,z)) for z in sets if z not in ng))
    for k,name,m in((2,'six_one.txt',46),(3,'six_two.txt',4)):
        T=sorted({canonical(config(C)) for C in dim[k]}); need(len(T)==m,'number of types')
        with open(name,'w') as h:
            for c in T:
                l=1
                for p in c:
                    for x in p: l=l*x.denominator//gcd(l,x.denominator)
                h.write(' '.join(str(int(x*l)) for p in c for x in p)+'\n')
    print('CLOSED: sets of integers',len(sets),', types with one free ratio 46, with two free ratios 4')
