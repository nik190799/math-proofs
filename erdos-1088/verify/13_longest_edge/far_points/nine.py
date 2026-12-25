# nine.py: N of 9 points and k far points x_1..x_k (|x_i p|>|qr|), each with class vector (3,3,3) (forced: 9 = 3*3 points; <=3 per class;
# class vectors with 4 or 5 classes are treated by vec).  General position of the x_i: NO two-cluster geometry is used.
# usage: build(parts): list of partitions (tuple of class indices for points 0..n-1), one for each far point.
# joint=True adds the 4-sets {x,x',p,q} with variables |x p|=|x' q| (and |xx'|=|xp|).
import sys,time
from itertools import combinations as C, permutations, product
from pysat.solvers import Solver
def build(parts,joint=False,off=()):
    n=len(parts[0]); k=len(parts); N=range(n); X=range(n,n+k); P=range(n+k); pr=list(C(P,2)); ids={}
    kind=lambda e:(e[0]>=n)+(e[1]>=n)       # 0 inner, 1 far-near, 2 far-far
    for e,f in C(pr,2):
        a,b=sorted((kind(e),kind(f)))
        if (a==0 and b==0) or (a>=1 and joint and not (kind(e)==kind(f)==1 and e[1]==f[1])): ids[e,f]=len(ids)+1
    def E(p,q,r,s):
        e=(min(p,q),max(p,q)); f=(min(r,s),max(r,s))
        if e==f: return True
        if e>f: e,f=f,e
        if kind(e)==kind(f)==1 and e[1]==f[1]: return parts[e[1]-n][e[0]]==parts[e[1]-n][f[0]]
        return ids.get((e,f),False)
    U=lambda e,f: joint is False and kind(e)>=1 and kind(f)>=1 and not(kind(e)==kind(f)==1 and e[1]==f[1])  # unknown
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
    inn=[e for e in pr if kind(e)==0]; out=[e for e in pr if kind(e)>0]
    for g in ([inn,out] if joint else [inn]):
        for a,b,c in C(g,3):
            ab,bc,ac=E(*a,*b),E(*b,*c),E(*a,*c); add([ac],[ab,bc]); add([ab],[ac,bc]); add([bc],[ab,ac])
    for q in C(P,4):
        far=sum(z>=n for z in q)
        if far>=2 and not joint: continue
        if 'tame' in off and far==0: continue
        add([E(*d,*e) for d,e in C(list(C(q,2)),2)],[])
    for z in N:
        for q in C([p for p in N if p!=z],5): add([],[E(z,q[0],z,r) for r in q[1:]])
    for p,q in C(N,2):
        for zz in C([z for z in P if z not in(p,q)],4): add([],[E(z,p,z,q) for z in zz])
    for z,w in C(P,2):
        for t in C([p for p in N if p not in(z,w)],3): add([],[E(x,t[0],x,t[i]) for x in(z,w) for i in(1,2)])
        R=[p for p in N if p not in(z,w)]
        if 'refl' in off: continue
        for (p,q),(u,v) in C(list(C(R,2)),2):
            if len({p,q,u,v})<4: continue
            an=[E(z,p,z,q),E(w,p,w,q),E(z,u,z,v),E(w,u,w,v)]
            if False in an: continue
            add([E(p,u,q,v)],an); add([E(p,v,q,u)],an)
    if () in cls: return len(ids),None,E
    return len(ids),[list(c) for c in cls],E
def mats(r):   # 3x3 matrices, sums 3, entries <=2, up to row/column permutations
    out=set()
    rows=[t for t in product(range(3),repeat=3) if sum(t)==3]
    for m in product(rows,repeat=3):
        if any(sum(c)!=3 for c in zip(*m)): continue
        out.add(min(tuple(tuple(m[i][j] for j in b) for i in a) for a in permutations(range(3)) for b in permutations(range(3))))
    return sorted(out)
def part(m):
    s=[]
    for row in m:
        for j,k in enumerate(row): s+=[j]*k
    return tuple(s)
if __name__=='__main__':
    base=(0,0,0,1,1,1,2,2,2)
    J='joint' in sys.argv
    for m in mats(3):
        t=time.time(); nv,cs,E=build([base,part(m)],J)
        if cs is None: print(m,'UNSAT trivially',flush=True); continue
        with Solver(name='cadical153',bootstrap_with=cs) as s:
            r=s.solve(); mod=s.get_model() if r else None
        print(m,'SAT' if r else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
        if r and not J:
            S=set(mod); lab={}; k=0
            for e in C(range(9),2):
                for f in lab:
                    if E(*e,*f) is True or E(*e,*f) in S: lab[e]=lab[f]; break
                else: lab[e]=k; k+=1
            for i in range(9): print('  ',' '.join('%2s'%('.' if i==j else lab[min(i,j),max(i,j)]) for j in range(9)))
