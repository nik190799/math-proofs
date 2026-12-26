# second.py PATTERN RADIUS N [L39] [T<seconds>]: Lemma 47, one of the two complete encodings (CaDiCaL), written separately from first.py and third.py. One size vector at a time; a refuted vector is reduced
# as long as it stays refuted, and all larger vectors are skipped. Rules: see (U1) to (U6) in the text; L39 = use Lemma 39. Two rules (reflection, three points) are added only
# when a model violates them. Options for tests: noarc notame noline norefl nocirc nobis leave out a rule.
# Patterns: P pentagon with centre, R, T2a = (Ta), T2b = (Tb), L5, L3, K9 = (Q).
import sys, math, time, itertools as it, random
from pysat.solvers import Solver
s3 = math.sqrt(3); h = s3/2; ph = (1+5**.5)/2
pa = (1-1/ph)/2
PAT = {'P': [(0,0),(1,0),(math.cos(math.radians(72))/ph, math.sin(math.radians(72))/ph),(1-math.cos(math.radians(72))/ph, math.sin(math.radians(72))/ph),(.5,-math.sin(math.radians(36))/ph),None],
 'R': [(0,0),(1,0),(.5,0),(.5,h/3),(.5,-h/3)],
 'T2a': [(0,0),(1,0),(.5,0)]+[(x,y) for x in (.25,.75) for y in (h/2,-h/2)],
 'T2b': [(0,0),(1,0),(.5,0),(.25,h/2),(.75,h/2),(.5,h)],
 'L5': [(k/5,0) for k in (0,5,1,2,3,4)], 'L3': [(0,0),(1,0),(1/3,0),(2/3,0)],
 'K9': [(0,0),(1,0),(.5,0),(.5,.5),(.5,-.5)]+[(x,y) for x in ((3-s3)/4,(1+s3)/4) for y in ((s3-1)/4,-(s3-1)/4)]}
c=PAT['P']; cx=.5; # centre: equidistant from (0,0) and (.5,c4y)
y4=c[4][1]; yc=(.25-y4*y4)/(-2*y4); PAT['P'][5]=(.5,yc)
S178=math.sin(math.radians(17.8)); dist=math.dist
def syms(P):
  out=[]
  for sx in (0,1):
    for sy in (1,-1):
      g=[]
      for x,y in P:
        q=(1-x if sx else x, sy*y); m=[i for i,z in enumerate(P) if dist(z,q)<1e-6]; g.append(m[0] if m else None)
      if None not in g: out.append(g)
  return out
def width(a,b,c):
  A=abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])); m=max(dist(a,b),dist(a,c),dist(b,c)); return A/m if m>0 else 0
MEM={}
def arc(P,R,x,ds):                                         # discs ds certainly in an open half plane seen from every point of disc x
  k=(tuple(P),R,x,ds)
  if k not in MEM:
    th=[(math.atan2(P[y][1]-P[x][1],P[y][0]-P[x][0]),math.asin(min(1,2*R/dist(P[y],P[x])))) for y in ds]; r=False
    for t,_ in th:
      rel=[((u-t+math.pi)%(2*math.pi)-math.pi,w) for u,w in th]
      r|=max(u+w for u,w in rel)-min(u-w for u,w in rel)<math.pi-1e-6
    MEM[k]=r
  return MEM[k]
def solve(P,R,vec,opt=(),tl=60):
  """False = refuted, True = model of the rules, None = time"""
  t0=time.time(); dc=[i for i,k in enumerate(vec) for _ in range(k)]; n=len(dc); prs=list(it.combinations(range(n),2)); pid={}
  for i,(a,b) in enumerate(prs): pid[a,b]=pid[b,a]=i
  dd=[dist(P[dc[a]],P[dc[b]]) for a,b in prs]; m=len(prs); V=[[0]*m for _ in range(m)]; nv=0; nb=[[] for _ in range(m)]
  for i in range(m):
    for j in range(i+1,m):
      if abs(dd[i]-dd[j])<=4*R+1e-9: nv+=1; V[i][j]=V[j][i]=nv; nb[i].append(j); nb[j].append(i)
  ev=lambda a,b,c,d: V[pid[a,b]][pid[c,d]]
  S=Solver(name='cadical153'); add=S.add_clause
  for i in range(m):                                       # transitivity (centre i of the path j-i-k)
    for j,k in it.combinations(nb[i],2):
      add([-V[i][j],-V[i][k]]+([V[j][k]] if V[j][k] else []))
  if 'notame' not in opt:
    for q in it.combinations(range(n),4):
      ps=[pid[x] for x in it.combinations(q,2)]; add([V[i][j] for i,j in it.combinations(ps,2) if V[i][j]])
  for q in it.combinations(range(n),3):
    if dc[q[0]]==dc[q[2]]: add([V[i][j] for i,j in it.combinations([pid[y] for y in it.combinations(q,2)],2)])
  if 'noline' not in opt:
    for p,q in prs:
      M=((P[dc[p]][0]+P[dc[q]][0])/2,(P[dc[p]][1]+P[dc[q]][1])/2); Z=[(z,ev(z,p,z,q)) for z in range(n) if z not in (p,q) and ev(z,p,z,q)]
      for (z,u),(w,v) in it.combinations(Z,2):
        if dc[z]!=dc[w] and width(M,P[dc[z]],P[dc[w]])>2*R+1e-9: add([-u,-v])
  # static forms of the circle, arc and bisector rules (the lazy part below then only finds the reflection and three-point rules)
  for x in range(n):
    O=[y for y in range(n) if y!=x]
    if 'nocirc' not in opt:
      for q in it.combinations(O,5):
        c=[-ev(x,a,x,b) for a,b in zip(q,q[1:])]
        if 0 not in c: add(c)
    if 'noarc' not in opt:
      for q in it.combinations(O,4):
        if any(dc[y]==dc[x] for y in q): continue
        c=[-ev(x,a,x,b) for a,b in zip(q,q[1:])]
        if 0 not in c and arc(P,R,dc[x],tuple(dc[y] for y in q)): add(c)
  if 'nobis' not in opt:
    for p,q in prs:
      Z=[ev(z,p,z,q) for z in range(n) if z not in (p,q) and ev(z,p,z,q)]
      for f in it.combinations(Z,4): add([-v for v in f])
  rnd=random.Random(1)
  while True:
    if time.time()-t0>tl: return None
    if not S.solve(): S.delete(); return False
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
          for q in it.combinations(ys,5): new.append([-ev(x,a,x,b) for a,b in zip(q,q[1:])])
        if 'noarc' not in opt:
          for q in it.combinations(ys,4):
            if any(dc[y]==dc[x] for y in q): continue
            th=[(math.atan2(P[dc[y]][1]-P[dc[x]][1],P[dc[y]][0]-P[dc[x]][0]),math.asin(min(1,2*R/dist(P[dc[y]],P[dc[x]])))) for y in q]
            for t,_ in th:
              rel=[((u-t+math.pi)%(2*math.pi)-math.pi,w) for u,w in th]
              if max(u+w for u,w in rel)-min(u-w for u,w in rel)<math.pi-1e-6: new.append([-ev(x,a,x,b) for a,b in zip(q,q[1:])]); break
    for z,w in prs:
      g={}
      for y in range(n):
        if y not in (z,w): g.setdefault((C(z,y),C(w,y)),[]).append(y)
      for ys in g.values():
        for p,q,r in it.combinations(ys,3): new.append([-ev(z,p,z,q),-ev(z,q,z,r),-ev(w,p,w,q),-ev(w,q,w,r)])
      if 'norefl' not in opt:
        for (p,q),(u,v) in it.combinations([pq for ys in g.values() for pq in it.combinations(ys,2)],2):
          if len({p,q,u,v})<4: continue
          pre=[-ev(z,p,z,q),-ev(w,p,w,q),-ev(z,u,z,v),-ev(w,u,w,v)]
          for a,b,c,d in ((p,u,q,v),(p,v,q,u)):
            if C(a,b)!=C(c,d): new.append(pre+([ev(a,b,c,d)] if ev(a,b,c,d) else []))
    if 'nobis' not in opt:
      for p,q in prs:
        for f in it.combinations([z for z in range(n) if z not in (p,q) and C(z,p)==C(z,q)],4): new.append([-ev(z,p,z,q) for z in f])
    for q in it.combinations(range(n),4):
      ps=[pid[x] for x in it.combinations(q,2)]
      if len({cls[i] for i in ps})==1: new.append([-V[i][j] for i,j in zip(ps,ps[1:])])
    if not new: S.delete(); return True
    if len(new)>2000: new=rnd.sample(new,2000)
    off=[sum(vec[:i]) for i in range(len(vec))]; inv={}
    for i in range(m):
      for j in nb[i]:
        if i<j: inv[V[i][j]]=(prs[i],prs[j])
    for cl in new:
      add(cl)
      for _ in range(6):                                   # images under renaming inside the discs
        g=[]
        for i,k in enumerate(vec): s=list(range(k)); rnd.shuffle(s); g+=[off[i]+a for a in s]
        o=[]
        for l in cl:
          (a,b),(c,d)=inv[abs(l)]; v=ev(g[a],g[b],g[c],g[d]); o.append(v if l>0 else -v)
        add(o)
if __name__=='__main__':
  name=sys.argv[1]; R=float(sys.argv[2]); N=int(sys.argv[3]); opt=set(sys.argv[4:]); P=PAT[name]; G=syms(P); nd=len(P); L39='L39' in opt; T0=time.time()
  TL=float(next((o[1:] for o in opt if o[0]=='T'),'2000')); V=set()
  mind=min(dist(p,q) for p,q in it.combinations(P,2)); assert not L39 or 2*R/mind<=S178
  assert 4*R<mind
  def rec(v,s):
    if len(v)==nd:
      if s==N: V.add(max(tuple(v[i] for i in g) for g in G))
      return
    for k in range(1 if len(v)<2 else 0,6):
      if s+k>N or s+k+5*(nd-len(v)-1)<N or (L39 and v and ((k==5 and max(v)>=4) or (k==4 and max(v)==5))): continue
      rec(v+[k],s+k)
  rec([],0); V=sorted(V,key=lambda v:(-max(v),v),reverse=True); ng=[]; cnt=[0,0,0]; big=0; ns=0
  cov=lambda v: any(all(a>=b for a,b in zip(v,x)) for x in ng)
  for t,v in enumerate(V):
    if cov(v): cnt[0]+=1; continue
    t1=time.time(); r=solve(P,R,v,opt); ns+=1; big=max(big,time.time()-t1)
    if r is not False: cnt[1 if r else 2]+=1; print(name,R,N,'SAT' if r else 'TIME',v,flush=True); 
    if r is False:
      cnt[0]+=1; u=list(v)                                 # shrink to a smaller refuted vector
      for i in sorted(range(nd),key=lambda i:u[i]):
        while u[i]>0:
          w=u[:]; w[i]-=1; ns+=1
          if solve(P,R,w,opt,8) is False: u=w
          else: break
      for g in G: 
        x=tuple(u[i] for i in g)
        if x not in ng: ng.append(x)
      if len(ng)<8 or ns%40<8: print('  nogood',u,'size',sum(u),'open',sum(not cov(x) for x in V[t+1:]),'%.0f'%(time.time()-T0),flush=True)
    if time.time()-T0>TL or cnt[1]>=5: print('stopped'); break
  print(name,'R',R,'N',N,sorted(opt),'vectors',len(V),'refuted',cnt[0],'SAT',cnt[1],'time-out',cnt[2],'nogoods',len(ng),'solves',ns,'slowest %.1f'%big,'time %.0f'%(time.time()-T0),flush=True)
