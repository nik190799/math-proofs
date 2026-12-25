# ktab.py: Lemma 33, second encoding (written separately from multi.py). N = n points, k far points (|xp|>|qr|). Uses only: tame, (H1), planarity rules proved by hand.
# usage ktab.py n k [flags to drop: axis,cent,iso6,eq4,refl,bis,circ,cls,tame] [solver]
import sys,itertools as I,time
from pysat.solvers import Solver
def rules(n,k,drop=()):
    P=list(I.combinations(range(n),2)); pid={}
    for i,(a,b) in enumerate(P): pid[a,b]=pid[b,a]=i
    v={};cnt=[0]
    def E(i,j):
        if i>j:i,j=j,i
        if (i,j) not in v: cnt[0]+=1; v[i,j]=cnt[0]
        return v[i,j]
    for i in range(len(P)):
        for j in range(i): E(j,i)
    s={}
    for x in range(k):
        for a,b in P: cnt[0]+=1; s[x,a,b]=s[x,b,a]=cnt[0]
    def eqd(z,a,b): # point z (0..n-1 near, n.. far) equidistant from a,b
        return s[z-n,a,b] if z>=n else E(pid[z,a],pid[z,b])
    C=[]
    m=len(P)
    for a,b,c in I.combinations(range(m),3):
        x,y,z=E(a,b),E(b,c),E(a,c); C+= [[-x,-y,z],[-x,-z,y],[-y,-z,x]]
    for f in range(k):
        for a,b,c in I.combinations(range(n),3):
            x,y,z=s[f,a,b],s[f,b,c],s[f,a,c]; C+= [[-x,-y,z],[-x,-z,y],[-y,-z,x]]
            if 'tame' not in drop: C.append([x,y,z,E(pid[a,b],pid[b,c]),E(pid[a,b],pid[a,c]),E(pid[a,c],pid[b,c])])
        if 'cls' not in drop:
            for q in I.combinations(range(n),4): C.append([-s[f,q[0],b] for b in q[1:]])
    if 'tame' not in drop:
        for q in I.combinations(range(n),4):
            e=[pid[p] for p in I.combinations(q,2)]; C.append([E(i,j) for i,j in I.combinations(e,2)])
    if 'eq4' not in drop:
        for q in I.combinations(range(n),4):
            e=[pid[p] for p in I.combinations(q,2)]; C.append([-E(e[0],j) for j in e[1:]])
    allp=range(n+k)
    if 'circ' not in drop:
        for z in range(n):
            for q in I.combinations([p for p in range(n) if p!=z],5): C.append([-E(pid[z,q[0]],pid[z,b]) for b in q[1:]])
    if 'bis' not in drop:
        for a,b in P:
            for q in I.combinations([z for z in allp if z not in(a,b)],4): C.append([-eqd(z,a,b) for z in q])
    if 'cent' not in drop:
        for t in I.combinations(range(n),3):
            for z,w in I.combinations([z for z in allp if z not in t],2):
                C.append([-eqd(z,t[0],t[1]),-eqd(z,t[1],t[2]),-eqd(w,t[0],t[1]),-eqd(w,t[1],t[2])])
    if 'refl' not in drop or 'axis' not in drop:
        for (p,q),(u,w) in I.combinations(P,2):
            if {p,q}&{u,w}: continue
            R=[z for z in allp if z not in(p,q,u,w)]
            for z,y in I.combinations(R,2):
                h=[-eqd(z,p,q),-eqd(y,p,q),-eqd(z,u,w),-eqd(y,u,w)]
                if 'refl' not in drop:
                    C.append(h+[E(pid[p,u],pid[q,w])]); C.append(h+[E(pid[p,w],pid[q,u])])
                if 'axis' not in drop:
                    for r in R:
                        if r in(z,y): continue
                        C.append(h+[-eqd(r,p,q),eqd(r,u,w)]); C.append(h+[eqd(r,p,q),-eqd(r,u,w)])
    if 'iso6' not in drop and n>=6:
        for q in I.combinations(range(n),6):
            # some triple scalene: aux vars
            aux=[]
            for t in I.combinations(q,3):
                key=('sc',)+t
                if key not in v:
                    cnt[0]+=1; v[key]=cnt[0]
                    a,b,c=pid[t[0],t[1]],pid[t[1],t[2]],pid[t[0],t[2]]
                    for i,j in((a,b),(b,c),(a,c)): C.append([-v[key],-E(i,j)])
                aux.append(v[key])
            C.append(aux)
    return C,s,E,pid
def parts(n):
    def r(n,m):
        if n==0: yield (); return
        for a in range(min(n,m,3),0,-1):
            for t in r(n-a,a): yield (a,)+t
    return [p for p in r(n,3) if len(p)<=5]
def lab(v): return tuple(i for i,a in enumerate(v) for _ in range(a))
def pairs(n):
    # orbits of pairs of partitions, cells <=2, first class vector >= second
    out=[];V=parts(n)
    for v1 in V:
        for v2 in V:
            if v2>v1: continue
            seen=set()
            def rec(rows,left):
                if len(rows)==len(v1):
                    if any(left): return
                    best=None
                    # canonical: permute columns of equal size, sort rows within equal sizes
                    for pc in I.permutations(range(len(v2))):
                        if any(v2[pc[i]]!=v2[i] for i in range(len(v2))): continue
                        M=tuple(sorted(((v1[i],)+tuple(rows[i][c] for c in pc) for i in range(len(v1))),reverse=True))
                        if best is None or M>best: best=M
                    seen.add(best); return
                for row in I.product(range(3),repeat=len(v2)):
                    if sum(row)==v1[len(rows)] and all(a<=b for a,b in zip(row,left)): rec(rows+[row],[b-a for a,b in zip(row,left)])
            rec([],list(v2))
            for M in seen:
                l1=[];l2=[]
                for i,r in enumerate(M):
                    for c,a in enumerate(r[1:]): l1+=[i]*a; l2+=[c]*a
                out.append((v1,v2,tuple(l1),tuple(l2)))
    return out
if __name__=='__main__':
    n,k=int(sys.argv[1]),int(sys.argv[2]); drop=sys.argv[3].split(',') if len(sys.argv)>3 else []; sv=sys.argv[4] if len(sys.argv)>4 else 'cadical195'
    t0=time.time(); C,s,E,pid=rules(n,k,drop); T=pairs(n) if k>1 else [(v,None,lab(v),None) for v in parts(n)]
    S=Solver(name=sv,bootstrap_with=C); r=[0,0]; sat=[]
    for v1,v2,l1,l2 in T:
        A=[]
        for a,b in I.combinations(range(n),2):
            A.append(s[0,a,b] if l1[a]==l1[b] else -s[0,a,b])
            if l2: A.append(s[1,a,b] if l2[a]==l2[b] else -s[1,a,b])
        ok=S.solve(assumptions=A); r[ok]+=1
        if ok: sat.append((v1,v2,l1,l2))
    print(f'n={n} k={k} drop={drop} {sv}: tables {len(T)} UNSAT {r[0]} SAT {r[1]} t={time.time()-t0:.1f}',sat[:3],flush=True)
    print('UNSAT in all tables' if r[1]==0 else 'SAT in %d tables'%r[1]); sys.exit(0 if r[1]==0 else 1)
