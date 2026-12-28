# larger_discs_first.py Ra Rc Rm ia ic im N CONFLICTS SECONDS: Lemma 63: all size vectors of sum N, with a point at a and at b, for the five discs of pattern (R) with the radii Ra (about a, b), Rc, Rm
# (ia, ic, im = 1: isosceles sets in the discs), with the encoding of larger.py.  The lemma: .0222 .0128 .0111 1 1 1 13 60000 60.
import sys,time,itertools as it,math
from larger import solve3
h=1/(2*math.sqrt(3)); P=[(0.,0.),(1.,0.),(.5,h),(.5,-h),(.5,0.)]
Ra,Rc,Rm=map(float,sys.argv[1:4]); ia,ic,im=map(int,sys.argv[4:7]); N=int(sys.argv[7]); BUD=int(sys.argv[8]); TL=float(sys.argv[9])
Rs=[Ra,Ra,Rc,Rc,Rm]; iso=[ia,ia,ic,ic,im]
SY=[(0,1,2,3,4),(1,0,2,3,4),(0,1,3,2,4),(1,0,3,2,4)]
ref=[]; t0=time.time(); op=[]
vs=sorted({max(tuple(v[i] for i in s) for s in SY) for v in it.product(range(1,6),range(1,6),range(6),range(6),range(6)) if sum(v)==N},key=lambda v:-max(v))
for v in vs:
    if max(v)==5 and sum(x>=4 for x in v)>1: continue  # Lemma 39
    if any(all(v[s[i]]>=u[i] for i in range(5)) for u in ref for s in SY): continue
    t=time.time(); I=[i for i in range(5) if v[i]]
    r,u=solve3([P[i] for i in I],[Rs[i] for i in I],[v[i] for i in I],[iso[i] for i in I],(),BUD,TL)
    if r is False:
        w=[0]*5
        for i,c in zip(I,u): w[i]=c
        ref.append(tuple(w)); print(v,'refuted',w,'%.1f'%(time.time()-t),flush=True)
    else: op.append(v); print(v,'SAT' if r else 'limit','%.1f'%(time.time()-t),flush=True)
print('vectors',len(vs),'open',op,'time %.0f'%(time.time()-t0)); print('RESULT','all refuted' if not op else 'NOT REFUTED'); sys.exit(bool(op))
