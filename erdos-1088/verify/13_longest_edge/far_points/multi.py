# multi.py n k [joint]: cluster N of n points and k far points; first two far points with fixed partitions (all SAT tables of pair.py),
# the other ones free.  joint: all 4-sets of N + X are tame too (|xp|=|x'q|, |xx'| variables; only far-near = inner is forbidden).
import sys,time
from itertools import combinations as C
from pysat.solvers import Solver
import pair
def build(n,k,parts,joint):
    P=range(n+k); N=range(n); X=range(n,n+k); pr=list(C(P,2)); ids={}
    kind=lambda e:(e[0]>=n)+(e[1]>=n)
    def fx(e,f):
        return parts[e[1]-n][e[0]]==parts[f[1]-n][f[0]] if kind(e)==kind(f)==1 and e[1]==f[1] and e[1]-n<len(parts) else None
    for e,f in C(pr,2):
        a,b=sorted((kind(e),kind(f)))
        if (a,b)==(0,1) or fx(e,f) is not None: continue
        if not joint and not((a,b)==(0,0) or ((a,b)==(1,1) and e[1]==f[1])): continue
        ids[e,f]=len(ids)+1
    def E(p,q,r,s):
        e=(min(p,q),max(p,q)); f=(min(r,s),max(r,s))
        if e==f: return True
        if e>f: e,f=f,e
        t=fx(e,f)
        return t if t is not None else ids.get((e,f),False)
    cls=set()
    def add(pos,neg):
        c=[]
        for l in pos:
            if l is True: return
            if l is not False: c.append(l)
        for l in neg:
            if l is False: return
            if l is not True: c.append(-l)
        cls.add(tuple(sorted(set(c))))
    if joint: groups=[pr]
    else: groups=[[e for e in pr if kind(e)==0]]+[[(p,x) for p in N] for x in X]
    for g in groups:
        for a,b,c in C(g,3):
            ab,bc,ac=E(*a,*b),E(*b,*c),E(*a,*c); add([ac],[ab,bc]); add([ab],[ac,bc]); add([bc],[ab,ac])
    for q in C(P,4):
        if sum(z>=n for z in q)>=2 and not joint: continue
        add([E(*d,*e) for d,e in C(list(C(q,2)),2)],[])
    for x in X:
        for q in C(N,4): add([],[E(x,q[0],x,r) for r in q[1:]])
    Q=P if joint else N
    for z in Q:
        for q in C([p for p in Q if p!=z],5): add([],[E(z,q[0],z,r) for r in q[1:]])
    for p,q in C(Q,2):
        for zz in C([z for z in P if z not in(p,q)],4): add([],[E(z,p,z,q) for z in zz])
    for z,w in C(P,2):
        R=[p for p in Q if p not in(z,w)]
        for t in C(R,3): add([],[E(x,t[0],x,t[i]) for x in(z,w) for i in(1,2)])
        for (p,q),(u,v) in C(list(C(R,2)),2):
            if len({p,q,u,v})<4: continue
            an=[E(z,p,z,q),E(w,p,w,q),E(z,u,z,v),E(w,u,w,v)]
            if False in an: continue
            add([E(p,u,q,v)],an); add([E(p,v,q,u)],an)
    # planar rules on N: eq4 (no 4 points with 6 equal distances), iso6 (6 points of S contain a scalene triple, Lemma 31(a))
    top=len(ids)
    for q in C(N,4):
        ds=list(C(q,2)); add([],[E(*ds[0],*d) for d in ds[1:]])
    if n>=6:
        sc={}
        for i,j,l in C(N,3):
            top+=1; a=sc[i,j,l]=top; cls|={(-a,-E(i,j,i,l)),(-a,-E(i,j,j,l)),(-a,-E(i,l,j,l))}
        for q in C(N,6): cls.add(tuple(sc[t] for t in C(q,3)))
    return top,(None if () in cls else [list(c) for c in cls]),E
def fixed(m):
    p=[];q=[]
    for i,r in enumerate(m):
        for j,a in enumerate(r): p+=[i]*a; q+=[j]*a
    return [tuple(p),tuple(q)]
if __name__=='__main__':
    n,k=int(sys.argv[1]),int(sys.argv[2]); J='joint' in sys.argv; t=time.time()
    ok,seen,sat=pair.two(n,False); left=[]
    for m in sat:
        nv,cs,E=build(n,k,fixed(m),J)
        if cs is None: continue
        with Solver(name='cadical153',bootstrap_with=cs) as s:
            if s.solve(): left.append(m)
    print('n',n,'k',k,'joint',J,'tables',len(sat),'SAT',len(left),'%.0fs'%(time.time()-t),flush=True)
    for m in left[:6]: print('   ',m)
