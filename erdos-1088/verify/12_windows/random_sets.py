# random tame sets with all circles about points <=4, containing O,p0..p3 at t0; exact in Z[zeta12] (coordinates in Q(sqrt3))
import sys,random,itertools,math
T=int(sys.argv[1]);random.seed(int(sys.argv[2]));tl=float(sys.argv[3])
# frame: p_k = zeta^( (k)*T/30 ), zeta=e^{i30deg}; element a=(a0..a3) in basis 1,z,z2,z3; z4=z2-1
def mul(a,b):
  r=[0]*7
  for i,x in enumerate(a):
    for j,y in enumerate(b): r[i+j]+=x*y
  for k in (6,5,4): r[k-2]+=r[k];r[k-4]-=r[k];r[k]=0
  return tuple(r[:4])
z=[(1,0,0,0)]
for _ in range(11): z.append(mul(z[-1],(0,1,0,0)))
def conj(a): return tuple(sum(a[k]*z[(12-k)%12][i] for k in range(4)) for i in range(4))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
from functools import lru_cache
@lru_cache(None)
def nr(a): return mul(a,conj(a))
def d(a,b): return nr(sub(a,b))
s=T//30;B=[z[k*s] for k in range(4)]+[(0,0,0,0)]
cpx=lambda a:sum(a[k]*complex(math.cos(k*math.pi/6),math.sin(k*math.pi/6)) for k in range(4))
R=range(-2,3) 
circ=[(a,d(B[0],B[n])) for a in range(4) for n in (1,2,3)]
cand=[a for a in itertools.product(R,repeat=4) if a not in B and any(d(a,B[i])==r for i,r in circ)]
axis=lambda a:d(a,B[0])==d(a,B[3])
cand=[a for a in cand if not axis(a) and abs(cpx(a))>=.05 and all(any(p==q for p,q in itertools.combinations([d(u,v) for u,v in itertools.combinations((a,)+Q,2)],2)) for Q in itertools.combinations(B,3))]
print('cand',len(cand),file=sys.stderr)
import time;t0=time.time();best=0;out=[]
rot=complex(math.cos(-1.5*math.radians(T)),math.sin(-1.5*math.radians(T)))
def fine(S,a):
  from collections import Counter
  if max(Counter(d(a,s) for s in S).values())>4: return False
  for s in S:
    if sum(d(s,u)==d(s,a) for u in S if u!=s)>=4: return False
  D={s:d(a,s) for s in S}
  for x,y,w in itertools.combinations(S,3):
    if len({D[x],D[y],D[w],d(x,y),d(x,w),d(y,w)})==6: return False
  return True
while time.time()-t0<tl:
  S=list(B);C=cand[:];random.shuffle(C)
  while C:
    a=C.pop()
    if fine(S,a): S.append(a)
  k=len(S)-5
  if k>best: best=k;print('best |K|',k,file=sys.stderr)
  out.append([cpx(a)*rot for a in S[5:]])
u={tuple(sorted((round(p.real,9),round(p.imag,9)) for p in o)):o for o in out}
print(len(u),'sets',file=sys.stderr)
for o in list(u.values())[:3000]: print(len(o),*['%.16g %.16g'%(p.real,p.imag) for p in o])
