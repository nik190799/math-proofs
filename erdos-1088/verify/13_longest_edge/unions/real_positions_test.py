# real_positions_test.py RADIUS SCALE: the geometric rules of second.py on real points with exact coincidences (mirror pairs in lines through several discs, common circles).
# SCALE != 1: the rules are evaluated for the radius SCALE*RADIUS (a planted error if < 1). Prints the violations of each rule.
import sys, math, random, itertools as it
from second import PAT, width, arc, dist
import second_large
PAT=dict(PAT, **second_large.PAT)                        # the two patterns with many discs as well
R=float(sys.argv[1]); sc=float(sys.argv[2]); r=R*sc; rnd=random.Random(5); cnt={}; ev_=0; bad={}
def dpt(c): t=rnd.uniform(0,6.2832); s=R*math.sqrt(rnd.random()); return (c[0]+s*math.cos(t),c[1]+s*math.sin(t))
def ind(p,P):
  for i,c in enumerate(P):
    if dist(p,c)<=R: return i
  return None
for name,P in PAT.items():
  for _ in range(250):
    X=[]
    for _ in range(3):                                   # a line through two discs, mirror pairs, points on it
      i,j=rnd.sample(range(len(P)),2); a,b=dpt(P[i]),dpt(P[j]); ux,uy=b[0]-a[0],b[1]-a[1]; l=math.hypot(ux,uy); ux/=l; uy/=l
      for q in range(4):
        p=dpt(P[rnd.randrange(len(P))]); h=-(p[0]-a[0])*uy+(p[1]-a[1])*ux; m=(p[0]+2*h*uy,p[1]-2*h*ux); X+= [p,m]
      for c in P:
        t=(c[0]-a[0])*ux+(c[1]-a[1])*uy+rnd.uniform(-R,R); X.append((a[0]+t*ux,a[1]+t*uy))
      X+=[a,b]
    for _ in range(3):                                   # circles
      z=dpt(P[rnd.randrange(len(P))]); w=dpt(P[rnd.randrange(len(P))]); q=dist(z,w); X+=[z,w]
      if q>4*R:
        for c in P:
          t=math.atan2(c[1]-z[1],c[0]-z[0])+rnd.uniform(-1,1)*R/max(q,.1); X.append((z[0]+q*math.cos(t),z[1]+q*math.sin(t)))
    Y=[(p,ind(p,P)) for p in X]; Y=[y for y in Y if y[1] is not None]; Y=list({(round(p[0],12),round(p[1],12)):(p,i) for p,i in Y}.values()); rnd.shuffle(Y); Y=Y[:26]; n=len(Y)
    D=[[dist(Y[a][0],Y[b][0]) for b in range(n)] for a in range(n)]; eq=lambda x,y: abs(x-y)<1e-10
    def rule(k,ok): cnt[k]=cnt.get(k,0)+1; bad[k]=bad.get(k,0)+(not ok)
    pr=list(it.combinations(range(n),2)); L=sorted((D[a][b],dist(P[Y[a][1]],P[Y[b][1]])) for a,b in pr)
    for (u,x),(v,y) in zip(L,L[1:]):
      if eq(u,v): rule('class',abs(x-y)<=4*r+1e-9)
    for p,q in pr:
      Z=[z for z in range(n) if z not in(p,q) and eq(D[z][p],D[z][q])]; A,B=P[Y[p][1]],P[Y[q][1]]; M=((A[0]+B[0])/2,(A[1]+B[1])/2)
      if D[p][q]<1e-6: continue
      for z,w in it.combinations(Z,2):
        if Y[z][1]!=Y[w][1]: rule('line',width(M,P[Y[z][1]],P[Y[w][1]])<=2*r+1e-9)
    for x in range(n):
      G={}
      for y in range(n):
        if y!=x and Y[y][1]!=Y[x][1]: G.setdefault(round(D[x][y],9),[]).append(y)
      for ys in G.values():
        for q in list(it.combinations(ys,4))[:60]:
          if arc(P,r,Y[x][1],tuple(Y[y][1] for y in q)):
            th=sorted(math.atan2(Y[y][0][1]-Y[x][0][1],Y[y][0][0]-Y[x][0][0]) for y in q); g=max([b-a for a,b in zip(th,th[1:])]+[th[0]+2*math.pi-th[-1]]); rule('arc',g>math.pi)
print('R',R,'scale',sc,'uses',cnt,'violations',bad)
