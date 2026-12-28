# larger.py: as cores.py, with a radius for each disc and the isosceles rule only where it is proved; rules (U1) to (U5) with one selector per point: an UNSAT core names the points that are enough. Glucose with a budget of conflicts.
import math,time,random,itertools as it
from math import dist
from pysat.solvers import Solver
from clauses import width,arc,syms,S178
MEM3={}
def arc3(P,Rs,x,ds):
  k=(tuple(map(tuple,P)),tuple(Rs),x,ds)
  if k not in MEM3:
    th=[(math.atan2(P[y][1]-P[x][1],P[y][0]-P[x][0]),math.asin(min(1,(Rs[x]+Rs[y])/dist(P[y],P[x])))) for y in ds]; r=False
    for t,_ in th:
      rel=[((u-t+math.pi)%(2*math.pi)-math.pi,w) for u,w in th]
      r|=max(u+w for u,w in rel)-min(u-w for u,w in rel)<math.pi-1e-6
    MEM3[k]=r
  return MEM3[k]
def solve3(P,Rs,vec,iso,opt=(),bud=20000,tl=20):
  """(False, core vector) = refuted, already by the points of the core; (True, None) = model of the rules, (None, None) = limit"""
  R=max(Rs); t0=time.time(); dc=[i for i,k in enumerate(vec) for _ in range(k)]; n=len(dc); prs=list(it.combinations(range(n),2)); pid={}
  for i,(a,b) in enumerate(prs): pid[a,b]=pid[b,a]=i
  iv=[(0.,2*Rs[dc[a]]) if dc[a]==dc[b] else (dist(P[dc[a]],P[dc[b]])-Rs[dc[a]]-Rs[dc[b]],dist(P[dc[a]],P[dc[b]])+Rs[dc[a]]+Rs[dc[b]]) for a,b in prs]; m=len(prs); V=[[0]*m for _ in range(m)]; nv=0; nb=[[] for _ in range(m)]
  for i in range(m):
    for j in range(i+1,m):
      if iv[i][0]<=iv[j][1]+1e-9 and iv[j][0]<=iv[i][1]+1e-9: nv+=1; V[i][j]=V[j][i]=nv; nb[i].append(j); nb[j].append(i)
  ev=lambda a,b,c,d: V[pid[a,b]][pid[c,d]]
  S=Solver(name='glucose4'); sel=[nv+1+p for p in range(n)]
  def add(cl,pts): S.add_clause(cl+[-sel[p] for p in set(pts)])
  for i in range(m):                                       # transitivity (centre i of the path j-i-k)
    for j,k in it.combinations(nb[i],2):
      add([-V[i][j],-V[i][k]]+([V[j][k]] if V[j][k] else []),prs[i]+prs[j]+prs[k])
  if 'notame' not in opt:
    for q in it.combinations(range(n),4):
      ps=[pid[x] for x in it.combinations(q,2)]; add([V[i][j] for i,j in it.combinations(ps,2) if V[i][j]],q)
  for q in it.combinations(range(n),3):
    if dc[q[0]]==dc[q[2]] and iso[dc[q[0]]]: add([V[i][j] for i,j in it.combinations([pid[y] for y in it.combinations(q,2)],2)],q)
  if 'noline' not in opt:
    for p,q in prs:
      M=((P[dc[p]][0]+P[dc[q]][0])/2,(P[dc[p]][1]+P[dc[q]][1])/2); Z=[(z,ev(z,p,z,q)) for z in range(n) if z not in (p,q) and ev(z,p,z,q)]
      for (z,u),(w,v) in it.combinations(Z,2):
        if dc[z]!=dc[w] and width(M,P[dc[z]],P[dc[w]])>2*R+1e-9: add([-u,-v],(p,q,z,w))
  # static forms of the circle, arc and bisector rules (the lazy part below then only finds the reflection and three-point rules)
  for x in range(n):
    O=[y for y in range(n) if y!=x]
    if 'nocirc' not in opt:
      for q in it.combinations(O,5):
        c=[-ev(x,a,x,b) for a,b in zip(q,q[1:])]
        if 0 not in c: add(c,q+(x,))
    if 'noarc' not in opt:
      for q in it.combinations(O,4):
        if any(dc[y]==dc[x] for y in q): continue
        c=[-ev(x,a,x,b) for a,b in zip(q,q[1:])]
        if 0 not in c and arc3(P,Rs,dc[x],tuple(dc[y] for y in q)): add(c,q+(x,))
  if 'nobis' not in opt:
    for p,q in prs:
      Z=[(ev(z,p,z,q),z) for z in range(n) if z not in (p,q) and ev(z,p,z,q)]
      for f in it.combinations(Z,4): add([-v for v,_ in f],[z for _,z in f]+[p,q])
  rnd=random.Random(1)
  while True:
    if time.time()-t0>tl: S.delete(); return None,None
    S.conf_budget(bud); r=S.solve_limited(assumptions=sel)
    if r is None: S.delete(); return None,None
    if r is False:
      co=S.get_core() or []; u=[0]*len(vec)
      for l in co: u[dc[l-nv-1]]+=1
      S.delete(); return False,u
    T=S.get_model(); new=[]; cls=list(range(m))
    for i in range(m):
      for j in nb[i]:
        if j<i and T[V[i][j]-1]>0: cls[i]=cls[j]; break
    C=lambda a,b: cls[pid[a,b]]
    for x in range(n):
      g={}
      for y in range(n):
        if y!=x: g.setdefault(C(x,y),[]).append(y)
      for ys in g.values():
        if 'nocirc' not in opt:
          for q in it.combinations(ys,5): new.append(([-ev(x,a,x,b) for a,b in zip(q,q[1:])],tuple(q)+(x,)))
        if 'noarc' not in opt:
          for q in it.combinations(ys,4):
            if any(dc[y]==dc[x] for y in q): continue
            th=[(math.atan2(P[dc[y]][1]-P[dc[x]][1],P[dc[y]][0]-P[dc[x]][0]),math.asin(min(1,(Rs[dc[x]]+Rs[dc[y]])/dist(P[dc[y]],P[dc[x]])))) for y in q]
            for t,_ in th:
              rel=[((u-t+math.pi)%(2*math.pi)-math.pi,w) for u,w in th]
              if max(u+w for u,w in rel)-min(u-w for u,w in rel)<math.pi-1e-6: new.append(([-ev(x,a,x,b) for a,b in zip(q,q[1:])],tuple(q)+(x,))); break
    for z,w in prs:
      g={}
      for y in range(n):
        if y not in (z,w): g.setdefault((C(z,y),C(w,y)),[]).append(y)
      for ys in g.values():
        for p,q,r in it.combinations(ys,3): new.append(([-ev(z,p,z,q),-ev(z,q,z,r),-ev(w,p,w,q),-ev(w,q,w,r)],(z,w,p,q,r)))
      if 'norefl' not in opt:
        for (p,q),(u,v) in it.combinations([pq for ys in g.values() for pq in it.combinations(ys,2)],2):
          if len({p,q,u,v})<4: continue
          pre=[-ev(z,p,z,q),-ev(w,p,w,q),-ev(z,u,z,v),-ev(w,u,w,v)]
          for a,b,c,d in ((p,u,q,v),(p,v,q,u)):
            if C(a,b)!=C(c,d): new.append((pre+([ev(a,b,c,d)] if ev(a,b,c,d) else []),(z,w,p,q,u,v)))
    if 'nobis' not in opt:
      for p,q in prs:
        for f in it.combinations([z for z in range(n) if z not in (p,q) and C(z,p)==C(z,q)],4): new.append(([-ev(z,p,z,q) for z in f],tuple(f)+(p,q)))
    for q in it.combinations(range(n),4):
      ps=[pid[x] for x in it.combinations(q,2)]
      if len({cls[i] for i in ps})==1: new.append(([-V[i][j] for i,j in zip(ps,ps[1:])],q))
    if not new: S.delete(); return True,None
    if len(new)>2000: new=rnd.sample(new,2000)
    off=[sum(vec[:i]) for i in range(len(vec))]; inv={}
    for i in range(m):
      for j in nb[i]:
        if i<j: inv[V[i][j]]=(prs[i],prs[j])
    for cl,pts in new:
      add(cl,pts)
      for _ in range(6):                                   # images under renaming inside the discs
        g=[]
        for i,k in enumerate(vec): s=list(range(k)); rnd.shuffle(s); g+=[off[i]+a for a in s]
        o=[]
        for l in cl:
          (a,b),(c,d)=inv[abs(l)]; v=ev(g[a],g[b],g[c],g[d]); o.append(v if l>0 else -v)
        add(o,[g[p] for p in pts])
