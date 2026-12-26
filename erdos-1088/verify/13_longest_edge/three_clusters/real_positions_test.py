# real cluster triples (shapes isosceles, not tame) against ALL geometric clauses of three_clusters.py; planted errors
import sys,random,cmath,math,itertools as I
from three_clusters import *
from pysat.solvers import Solver
R=random.Random(54); e=lambda x:cmath.exp(1j*math.radians(x))
def shp(n):
    if n==3: t=R.choice([R.uniform(1,180),60,R.uniform(55,65)]); P=[0,1,e(t)]
    else:
        k=R.random()
        if k<.5: t=R.choice([R.uniform(1,179),30,60,120,150]); P=[0,1,e(t),e(-t)]
        elif k<.8: t=math.radians(R.choice([R.uniform(2,45),30,45])); P=[1,-1,1j*math.tan(t),-1j*math.tan(t)]
        else: P=[e(72*i) for i in range(4)]
    R.shuffle(P); r=e(R.uniform(0,360)); return [p*r for p in P]
diam=lambda P:max(abs(p-q) for p in P for q in P)
def sample(ns,big):
    while 1:
        A,B,C=[shp(n) for n in ns]
        s=max(abs(p-A[0]) for p in A); u=R.uniform(.6,1)*big/16; A=[(p-A[0])/s*u for p in A]
        s=max(abs(p-B[0]) for p in B); u=R.uniform(.6,1)*big/16; B=[1+(p-B[0])/s*u for p in B]
        s=diam(C); u=R.uniform(.6,1)*.08; m=complex(R.uniform(.3,.7),R.uniform(.6,.9)); C=[m+(p-C[0])/s*u for p in C]
        r=[abs(c-x) for c in C for x in (0,1)]
        if max(r)>1 or min(r)<.715 or max(r)<.875 or max(r)-min(r)>.16: continue
        P=A+B+C
        if any(abs(p-q)>=1 for p,q in I.combinations(P,2) if {p,q}!={A[0],B[0]}): continue
        return A,B,C
def st(z,ax,th):
    d=math.degrees(cmath.phase(z/ax))%360
    for j,(c,w) in enumerate(((0,90-th),(90,th),(180,90-th),(270,th))):
        if abs((d-c+180)%360-180)<=w: return j
def run(ns,N,step,big=1,plant=None):
    cl,ST,EQ,LT,K,info,n=build(ns,step,['tame','share']); S=Solver(name='cadical153',bootstrap_with=cl); bad=0
    for _ in range(N):
        cs=list(sample(ns,big))
        dirs={(0,1):1,(0,2):None,(1,2):None}
        def cen(P):  # centre of a disc as in the claim
            return P
        # minimal enclosing disc of C (pairs/triples)
        C=cs[2]; best=None
        cand=[(p+q)/2 for p,q in I.combinations(C,2)]
        for p,q,r in I.combinations(C,3):
            q1,r1=q-p,r-p; D=2*(q1.real*r1.imag-q1.imag*r1.real)
            if abs(D)>1e-9: cand.append(p+1j*(r1*abs(q1)**2-q1*abs(r1)**2)/D)
        M=min(cand,key=lambda m:max(abs(m-c) for c in C)); ax={(0,1):1,(0,2):M,(1,2):M-1}
        if plant=='axis': ax={f:x*e(35) for f,x in ax.items()}
        th={(0,1):TAB,(0,2):TC,(1,2):TC}
        key=lambda f:(lambda p,q:st(q-p,ax[f],th[f]) in (0,1))
        import functools
        so=lambda P,f:sorted(P,key=functools.cmp_to_key(lambda p,q:-1 if key(f)(p,q) else 1))
        cs=[[cs[0][0]]+so(cs[0][1:],(0,1)),[cs[1][0]]+so(cs[1][1:],(0,1)),so(C,(0,2))]
        if plant=='shape': cs=[[p.real+1.35j*p.imag for p in P] for P in cs]
        P=sum(cs,[]); d=lambda x:abs(P[x[0]]-P[x[1]]); a=[]
        for (f,p,q),v in ST.items():
            if p<q: j=st(P[q]-P[p],ax[f],th[f]); a+=[v[i] if i==j else -v[i] for i in range(4)]
        for (x,y),v in EQ.items(): a.append(v if abs(d(x)-d(y))<1e-9 else -v)
        for (x,y),v in LT.items(): a.append(v if d(x)<d(y)-1e-9 else -v)
        bad+=not S.solve(assumptions=a)
    print(ns,'step',step,'clusters x',big,'plant',plant,'refused',bad,'of',N,flush=True)
if __name__=='__main__':
    for ns in ((4,3,4),(4,4,4)):
        run(ns,1500,2.); run(ns,200,2.,1,'axis'); run(ns,200,2.,1,'shape'); run(ns,200,2.,3)
