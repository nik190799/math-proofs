# second_large.py PATTERN RADIUS N SECONDS [L39] [OPTIONS]: Lemma 47 for the two patterns with many discs, PG (5 vertices of a regular pentagon with diagonal ab, 5 crossings of
# its diagonals, centre) and H (30 degrees). Rules and solve() of second.py; options for tests as there (notame noarc ... leave out a rule). The size vectors are proposed by a SAT solver (cardinality >= N) until the refuted minimal vectors exclude all of them.
import sys, math, time
from pysat.solvers import Solver
from pysat.card import CardEnc
from second import solve, syms, S178, dist
f=(1+5**.5)/2; c=(.5,math.tan(math.radians(18))/2); ang=[math.atan2(-c[1],-.5)+2*math.pi*k/5 for k in range(5)]; Ro=dist(c,(0,0))
out=[(c[0]+Ro*math.cos(t),c[1]+Ro*math.sin(t)) for t in ang]; inn=[(c[0]-Ro/f**2*math.cos(t),c[1]-Ro/f**2*math.sin(t)) for t in ang]
b=min(range(5),key=lambda i:dist(out[i],(1,0))); P=[(0.,0.),(1.,0.)]+[out[i] for i in range(5) if i not in (0,b)]+inn+[c]; assert dist(out[b],(1,0))<1e-12
w=math.sqrt(3); PAT={'PG':P,'H':[(0.,0.),(1.,0.),(.5,1-w/2),(1-w/2,.5),(1-w/2,-.5),(.5,w/2-1),(.5,w/2),(w/2,.5),((3-w)/2,(w-1)/2),((3-w)/2,(1-w)/2)]}
if __name__=='__main__':
  nm=sys.argv[1]; P=PAT[nm]; R=float(sys.argv[2]); N=int(sys.argv[3]); TL=float(sys.argv[4]); L39='L39' in sys.argv; opt=tuple(sys.argv[5:]); nd=len(P); mind=min(dist(p,q) for i,p in enumerate(P) for q in P[:i]); assert 4*R<mind and 2*R/mind<=S178
  G=syms(P); print('points',[(round(x,6),round(y,6)) for x,y in P],'symmetries',len(G),flush=True); X=lambda d,k: 5*d+k; T0=time.time()
  M=Solver(name='cadical153'); [M.add_clause([-X(d,k),X(d,k-1)]) for d in range(nd) for k in range(2,6)]; M.add_clause([X(0,1)]); M.add_clause([X(1,1)])
  cn=CardEnc.atleast([X(d,k) for d in range(nd) for k in range(1,6)],N,top_id=5*nd,encoding=1); [M.add_clause(x) for x in cn.clauses]
  if L39: [M.add_clause([-X(i,5),-X(j,4)]) for i in range(nd) for j in range(nd) if i!=j]
  ns=0; ng=0
  while True:
    if not M.solve(): print(nm,'R',R,'N',N,'UNSAT: no',N,'points; minimal vectors',ng,'solves',ns,'time %.0f'%(time.time()-T0)); break
    m=set(M.get_model()); v=[sum(X(d,k) in m for k in range(1,6)) for d in range(nd)]
    while sum(v)>N: i=max(range(nd),key=lambda i:v[i]); v[i]-=1      # N points are enough
    r=solve(P,R,v,opt,60); ns+=1
    if r is not False: print(nm,'R',R,'N',N,'SAT' if r else 'TIME',v,'after',ng,'%.0f s'%(time.time()-T0)); break
    u=v[:]
    for i in sorted(range(nd),key=lambda i:u[i]):
      while u[i]>0:
        w=u[:]; w[i]-=1; ns+=1
        if solve(P,R,w,opt,5) is False: u=w
        else: break
    for g in G: M.add_clause([-X(d,u[g[d]]) for d in range(nd) if u[g[d]]]); ng+=1
    if time.time()-T0>TL: print('stopped, minimal vectors',ng); break
  sys.exit(0 if not M.solve() else 1)
