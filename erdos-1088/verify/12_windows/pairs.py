# independent source of true pairs: z on circle a, z' on circle b, two random equalities solved by Newton, kept if the 7 points are tame
import numpy as np,sys,itertools,math
T=float(sys.argv[1]);rng=np.random.default_rng(int(sys.argv[2]));NT=int(sys.argv[3])
t=math.radians(T);B=np.array([[math.cos((k-1.5)*t),math.sin((k-1.5)*t)] for k in range(4)]+[[0,0]])
cn=[2*math.sin(n*t/2) for n in range(4)]
def pt(a,n,f): return B[a]+cn[n]*np.array([math.cos(f),math.sin(f)])
E=list(itertools.combinations(range(7),2));Q=list(itertools.combinations(range(7),4))
# equalities that involve z or z'
EQ=[(e,f) for e,f in itertools.combinations(range(21),2) if (E[e][1]>=5 or E[f][1]>=5)]
def dist(P): return np.array([math.hypot(*(P[i]-P[j])) for i,j in E])
Qe=[[E.index(p) for p in itertools.combinations(q,2)] for q in Q]
def tame(d,eps=1e-9): return all(np.min(np.diff(np.sort(d[q])))<eps for q in Qe)
out=set()
for _ in range(NT):
  a,b=rng.integers(0,4,2);n,m=rng.integers(1,4,2);x=rng.uniform(0,2*math.pi,2)
  i,j=rng.integers(0,len(EQ),2);es=(EQ[i],EQ[j])
  F=lambda x:(lambda d:np.array([d[e]-d[f] for e,f in es]))(dist(np.vstack([B,pt(a,n,x[0]),pt(b,m,x[1])])))
  try:
    for it in range(12):
      y=F(x)
      if abs(y).max()<1e-13:break
      J=np.array([(F(x+h)-y)/1e-7 for h in (np.array([1e-7,0]),np.array([0,1e-7]))]).T
      x=x-np.linalg.solve(J,y)
  except Exception: continue
  if not np.all(np.isfinite(x)) or abs(F(x)).max()>1e-12: continue
  z,w=pt(a,n,x[0]),pt(b,m,x[1]);d=dist(np.vstack([B,z,w]))
  if d.min()<1e-6: continue
  if min(math.hypot(*z),math.hypot(*w))<.05+1e-6 or abs(math.hypot(*z)-1)<1e-7 or abs(math.hypot(*w)-1)<1e-7: continue
  if abs(z[1])<1e-7 or abs(w[1])<1e-7: continue
  if tame(d): out.add((round(z[0],10),round(z[1],10),round(w[0],10),round(w[1],10)))
print(T,len(out),file=sys.stderr)
for o in out: print(2,'%.12g %.12g %.12g %.12g'%o)
