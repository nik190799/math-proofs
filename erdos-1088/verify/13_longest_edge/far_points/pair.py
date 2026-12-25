# pair.py n: all pairs of class partitions (contingency tables) for two far points x, x' of a cluster N of n points; SAT/UNSAT for each.
# classes <=3 points, <=5 classes; no table entry 3 (two centres of one triple).  Tables up to row/column permutations and transposition.
import sys,time
from itertools import permutations
from pysat.solvers import Solver
from nine import build
def vecs(n,m=3,k=5):
    if n==0: yield (); return
    if k==0: return
    for a in range(min(m,n),0,-1):
        for r in vecs(n-a,a,k-1): yield (a,)+r
def vec_sat(v):
    cl=tuple(i for i,a in enumerate(v) for _ in range(a)); nv,cs,E=build([cl])
    if cs is None: return False
    with Solver(name='cadical153',bootstrap_with=cs) as s: return s.solve()
def canon(m):
    best=None
    for t in (m,tuple(zip(*m))):
        if best is not None and len(t)>len(best): continue
        for a in permutations(range(len(t))):
            c=tuple(sorted(zip(*[t[i] for i in a]),reverse=True)); c=(len(t),c)
            if best is None or c>best0: best0=c; best=t
    return best0
def tables(u,v):
    def rows(a,cap):
        if not cap: 
            if a==0: yield ()
            return
        for x in range(min(a,cap[0],2),-1,-1):
            for r in rows(a-x,cap[1:]): yield (x,)+r
    def rec(i,cap):
        if i==len(u):
            if not any(cap): yield ()
            return
        for r in rows(u[i],cap):
            for t in rec(i+1,tuple(c-x for c,x in zip(cap,r))): yield (r,)+t
    return rec(0,tuple(v))
def key(m):   # canonical form under row perms (sorted) and column perms
    k=None
    for t in (m,tuple(zip(*m))):
        for a in permutations(range(len(t[0]))):
            c=tuple(sorted((tuple(r[j] for j in a) for r in t),reverse=True))
            if k is None or c>k: k=c
    return k
def two(n,say=True):
    ok=[v for v in vecs(n) if vec_sat(v)]
    seen=set(); sat=[]
    for i,u in enumerate(ok):
        for v in ok[i:]:
            for m in tables(u,v): seen.add(key(m))
    t=time.time()
    for m in sorted(seen,reverse=True):
        p=[];q=[]
        for i,r in enumerate(m):
            for j,a in enumerate(r): p+=[i]*a; q+=[j]*a
        nv,cs,E=build([tuple(p),tuple(q)])
        if cs is None: continue
        with Solver(name='cadical153',bootstrap_with=cs) as s:
            if s.solve(): sat.append(m)
    if say: print(n,'one-point vectors SAT:',ok,'tables',len(seen),'SAT',len(sat),'%.0fs'%(time.time()-t),flush=True)
    return ok,seen,sat
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        ok,seen,sat=two(n)
        for m in sat[:12]: print('   ',m)
