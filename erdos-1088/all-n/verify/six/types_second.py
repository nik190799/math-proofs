# Second program for the list of types_six.py. It works with linear subspaces (row-reduced equations between the gaps) instead of cones and rays, and compares types by the subspace of
# R^6 that is spanned by (1,...,1) and the coordinates of the points. A subspace has a member with all gaps >0 if and only if the supports of its nonnegative vectors of minimal
# support cover all five gaps; these vectors are found by setting sets of gaps to zero.
import itertools as I,sys
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
from math import gcd
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
D=list(I.combinations(range(6),2)); V={d:tuple(int(d[0]<=k<d[1]) for k in range(5)) for d in D}
def rref(rows):
    M=[list(map(F,r)) for r in rows]; o=[]
    for c in range(len(M[0])):
        p=next((r for r in M if r[c]),None)
        if p is None: continue
        M.remove(p); p=[x/p[c] for x in p]; M=[[a-r[c]*b for a,b in zip(r,p)] for r in M]; o=[[a-r[c]*b for a,b in zip(r,p)] for r in o]+[p]
    return tuple(tuple(r) for r in o)
def null(eq):
    piv=[next(i for i,x in enumerate(r) if x) for r in eq]; B=[]
    for f in range(5):
        if f in piv: continue
        v=[F(0)]*5; v[f]=F(1)
        for r,p in zip(eq,piv): v[p]=-r[f]
        B.append(v)
    return B
unit=[[int(i==k) for i in range(5)] for k in range(5)]
@lru_cache(None)
def positive(eq):
    cov=set()
    for k in range(5):
        for Z in I.combinations(range(5),k):
            B=null(rref(list(eq)+[unit[z] for z in Z]))
            if len(B)==1 and (all(x>=0 for x in B[0]) or all(x<=0 for x in B[0])): cov|={i for i in range(5) if B[0][i]}
    return len(cov)==5
def vals(eq): B=null(eq); return {d:tuple(sum(a*b for a,b in zip(V[d],v)) for v in B) for d in D}
def goodset(v,m):
    for Q in I.combinations(range(6),m):
        p=list(I.combinations(Q,2))
        if len({v[d] for d in p})==len(p): return p
def add(e,a,b): return rref(list(e)+[[x-y for x,y in zip(V[a],V[b])]])
seen={()}; todo=[()]; leaf=set()
while todo:
    e=todo.pop(); p=goodset(vals(e) if e else V,5)
    if p is None: leaf.add(e); continue
    for a,b in I.combinations(p,2):
        n=add(e,a,b)
        if n not in seen and positive(n): seen.add(n); todo.append(n)
clo=set(leaf); todo=list(leaf)
while todo:
    e=todo.pop(); v=vals(e)
    for a,b in I.combinations(D,2):
        if v[a]!=v[b]:
            n=add(e,a,b)
            if n not in clo and positive(n): clo.add(n); todo.append(n)
rev=lambda e:rref([tuple(reversed(r)) for r in e]); dim=defaultdict(set)
for e in clo: need(goodset(vals(e),5) is None,'good five'); dim[5-len(e)].add(min(e,rev(e)))
print('subspaces',len(seen),'leaves',len(leaf),'with special members, up to reflection',{k:len(z) for k,z in sorted(dim.items())}); need({k:len(z) for k,z in dim.items()}=={1:130,2:244,3:14},'numbers')
need({k:sum(goodset(vals(e),4) is None for e in z) for k,z in dim.items()}=={1:1,2:0,3:0},'sets without a good four')
low=lambda p:min(p,tuple(p[5]-x for x in reversed(p))); mine=set()
for e in dim[1]:
    b=null(e)[0]; l=1
    for x in b: l=l*x.denominator//gcd(l,x.denominator)
    g=[abs(int(x*l)) for x in b]; k=gcd(*g); mine.add(low(tuple(sum(g[:i])//k for i in range(6))))
need(mine=={low(tuple(map(int,l.split()))) for l in open('six_sets.txt')}|{(0,1,2,3,4,5)},'sets of integers')
def canonical(P):
    cols=[[F(1)]*6]+[list(map(F,c)) for c in zip(*P)]; return min(rref([[c[i] for i in s] for c in cols]) for s in I.permutations(range(6)))
for k,name,m in((2,'six_one.txt',46),(3,'six_two.txt',4)):
    c={canonical([[sum(v[:i]) for v in null(e)] for i in range(6)]) for e in dim[k]}; f=[list(map(int,l.split())) for l in open(name)]
    t={canonical([r[k*i:k*i+k] for i in range(6)]) for r in f}; print(k-1,'free ratios:',len(c),'and',len(t)); need(c==t and len(c)==len(f)==m,name)
print('CLOSED: the same 130 sets, 46 and 4 types')
