# Search over the clusters written by clusters.cpp. usage: search.py FILE 30|60 HALFWIDTH CAP_NEAR_O
import sys,networkx as nx,math,itertools
from functools import lru_cache
T0=int(sys.argv[2]);W=float(sys.argv[3]);NW=int(sys.argv[4])
R=[l.split() for l in open(sys.argv[1])]
n=len(R);X=[(float(r[3]),float(r[4]),float(r[5])*1.01+1e-9) for r in R];w=[int(r[6]) for r in R];N=[set(map(int,r[7:])) for r in R]
g=nx.Graph();g.add_nodes_from(range(n))
for i in range(n):
  for j in range(i):
    if math.hypot(X[i][0]-X[j][0],X[i][1]-X[j][1])<=(X[i][2]+X[j][2])*1.5: g.add_edge(i,j)
C=[sorted(c) for c in nx.connected_components(g)]
wh={i:k for k,c in enumerate(C) for i in c}
D=[];multi=set()
for k,c in enumerate(C):
  x0,x1=min(X[i][0]-X[i][2] for i in c),max(X[i][0]+X[i][2] for i in c);y0,y1=min(X[i][1]-X[i][2] for i in c),max(X[i][1]+X[i][2] for i in c)
  cx,cy=(x0+x1)/2,(y0+y1)/2
  D.append((cx,cy,max(math.hypot(X[i][0]-cx,X[i][1]-cy)+X[i][2] for i in c)))
  if any(w[i] for i in c) or any(j in N[i] for i in c for j in c): multi.add(k)
m=len(D);adj=[set() for _ in range(m)]
for i in range(n):
  for j in N[i]:
    if wh[i]!=wh[j]: adj[wh[i]].add(wh[j]);adj[wh[j]].add(wh[i])
t=math.radians(T0);B=[(math.cos((k-1.5)*t),math.sin((k-1.5)*t),1.5*W+1e-9) for k in range(4)]+[(0,0,1e-9)]
P=D+B;nm=len(P);bs=list(range(m,nm));O=nm-1
# multi disc at O has radius 0.05
def dd(i,j,ri=None): 
  return math.hypot(P[i][0]-P[j][0],P[i][1]-P[j][1]),(P[i][2] if ri is None else ri)+P[j][2]+1e-9
d={(i,j):dd(i,j) for i in range(nm) for j in range(nm)}
def E(a,b): return abs(a[0]-b[0])<=a[1]+b[1]
@lru_cache(None)
def ok(q):
  e=[d[a,b] for a,b in itertools.combinations(q,2)]
  return any(E(a,b) for a,b in itertools.combinations(e,2))
QR={k:P[k][2] for k in multi}
QR[O]=ON=0.05   # N: points at distance <0.05 from O, no cells
base_in={}      # base point inside a multi disc
for k in multi: base_in[k]=[b for b in bs if math.hypot(P[k][0]-P[b][0],P[k][1]-P[b][1])<=QR[k]+P[b][2]]
base_in[O]=[O]
@lru_cache(None)
def bad(q,x,y):  # certainly x or y on the bisector of any two points of S in disc q
  a=dd(q,x,QR[q]);b=dd(q,y,QR[q]);c=d[x,y];z=(QR[q],QR[q]+1e-9)
  return not any(E(u,v) for u,v in ((a,b),(a,c),(b,c),(a,z),(b,z),(c,z)))
@lru_cache(None)
def line(q,x,y): # can a line meeting disc q meet disc x and disc y
  vx=(P[x][0]-P[q][0],P[x][1]-P[q][1]);vy=(P[y][0]-P[q][0],P[y][1]-P[q][1])
  lx,ly=math.hypot(*vx),math.hypot(*vy)
  s=abs(vx[0]*vy[1]-vx[1]*vy[0])/lx/ly
  ax,ay=(QR[q]+P[x][2])/lx,(QR[q]+P[y][2])/ly
  if ax>.7 or ay>.7: return True
  return math.asin(min(1,s))<=math.asin(ax)+math.asin(ay)+1e-9
def cover(q,S): # all covers E (as sets chosen by branching), pairwise in line
  S=[s for s in S if s!=q and s not in base_in[q]]
  prs=[(x,y) for x,y in itertools.combinations(S,2) if bad(q,x,y)]
  out=[]
  def go(E0,i):
    while i<len(prs) and (prs[i][0] in E0 or prs[i][1] in E0): i+=1
    if i==len(prs): return [E0]
    r=[]
    for v in prs[i]:
      if all(line(q,v,u) for u in E0): r+=go(E0|{v},i+1)
    return r
  return go(frozenset(),0)
def cap(q):
  # covers by base points only
  cv=cover(q,bs)
  if q==O: return NW
  if not cv: return -1
  nb=len(base_in[q])
  # each pair bisector contains a full cover; common far point?
  com=frozenset.intersection(*cv)
  far=[b for b in bs if b not in base_in[q]]
  names=lambda s:[('p%d'%(b-m) if b!=O else 'O') for b in s]
  print('multi',q,['%.4f'%z for z in P[q]],'base in',names(base_in[q]),'covers',[names(c) for c in cv],end=' ')
  if com:
    c=next(iter(com)); off=[b for b in far if not line(q,c,b)]
    if off: print('-> common',names([c]),'off line',names(off),'cap |M|<=3');return 3-nb
  # two classes with perpendicular-ish single centres: every pair is on a circle about c1 or about c2
  s=sorted({frozenset(c) for c in cv},key=len)
  mins=[c for c in s if not any(e<c for e in s)]
  if len(mins)==2 and all(len(c)==1 for c in mins):
    a,b=[next(iter(c)) for c in mins]
    # pairs sharing a coordinate, any three points on a common circle about a or about b (two such circles meet once in the disc if a,q,b not in line)
    if not line(q,a,b):
      off1=[x for x in far if not line(q,a,x)];off2=[x for x in far if not line(q,b,x)]
      if off1 and off2: print('-> two centres, cap |M|<=3');return 3-nb
  print('-> cap 4');return 4-(nb>0)
CP={q:cap(q) for q in sorted(multi)+[O]}
print('clusters',m,'multi caps',CP)
V=[(k,0) for k in range(m)]+[(k,1) for k in multi if CP[k]>1]+[(O,1)]
wt=lambda v:CP[v[0]] if v[1] else 1
best=0;sol=None;cnt=0
def okall(cur): 
  S=[v[0] for v in cur if v[0]!=O]+bs
  return all(cover(v[0],S) for v in cur if v[1])
def comp(u,v):
  if u[0]==v[0]: return False
  if O in (u[0],v[0]): return True
  return v[0] in adj[u[0]]
Vadj={v:{u for u in V if comp(u,v)} for v in V}
def rec(cur,wc,cand):
  global best,sol,cnt
  cnt+=1
  if wc>best: best=wc;sol=list(cur)
  cols=[]
  for v in sorted(cand,key=lambda v:-wt(v)):
    for c in cols:
      if all(u not in Vadj[v] for u in c): c.append(v);break
    else: cols.append([v])
  order=[];b=0
  for c in cols:
    b+=max(map(wt,c));order+=[(b,v) for v in c]
  rem=set(cand)
  for b,v in reversed(order):
    if wc+b<=best: return
    rem.discard(v);nc=cur+[v]
    if not okall(nc): continue
    K=[u[0] for u in cur if u[0]!=O];new=[]
    for u in rem:
      if u not in Vadj[v]: continue
      if u[0]!=O and v[0]!=O:
        if not all(ok(tuple(sorted((a,u[0],v[0],x)))) for a in K for x in bs): continue
        if not all(ok(tuple(sorted((a,c,u[0],v[0])))) for a,c in itertools.combinations(K,2)): continue
      if (u[1] or v[1]) and not okall([v,u]): continue
      new.append(u)
    rec(nc,wc+wt(v),new)
rec([],0,V)
print('max weight',best,'nodes',cnt)
for v in sorted(sol): print(v,wt(v),['%.4f'%z for z in P[v[0]]],'|z|=%.4f ang %.2f'%(math.hypot(*P[v[0]][:2]),math.degrees(math.atan2(P[v[0]][1],P[v[0]][0]))))
sys.exit(0 if T0!=30 or best<=13 else 1)
