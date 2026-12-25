# Lemma 34, second program: tests on real point sets (floating point).   python3 controls.py WORK SETS SECONDS
# (a) SETS random 8-point sets with a far point and many equal distances; they are not tame, so only the clauses that hold for every plane set,
#     the lemmas from angles and the impossible patterns are tested on them: none may be violated.
# (b) every impossible pattern of the search is attacked numerically (least squares, 25 random starts each, at most SECONDS): none may be realised.
import sys, random, math, itertools as it, pickle, time
import numpy as np
from scipy.optimize import least_squares
from encoding import Enc
from angles import images
import search as run, patterns as alg
lp,ap,res,_,_=pickle.load(open(sys.argv[1]+'/lemmas.pkl','rb'))
random.seed(5); np.random.seed(5); T0=time.time()
def sample():
    """symmetric point sets with a far point and rich equalities: points on few circles about z, angles in a small arithmetic grid,
    or subsets of a lattice / pentagon / triangular grid seen from a far point"""
    t=random.random()
    if t<.5:
        k=random.choice([2,3,4]); st=random.uniform(.01,.12); r=[1.0]
        while len(r)<k:
            # choose radius so that a cross distance equals an existing chord if possible
            i,j=random.randint(1,5),random.randint(0,5); c=2*math.sin(i*st/2)*random.choice(r); b=random.choice(r)
            q=c*c-(b*math.sin(j*st))**2
            r.append(b*math.cos(j*st)+random.choice((1,-1))*math.sqrt(q) if q>0 else 1+st*random.randint(1,6))
        return [(x*math.cos(a*st),x*math.sin(a*st)) for x in r for a in range(6)],(0.,0.)
    if t<.65: G=[(i,j) for i in range(4) for j in range(4)]
    elif t<.8: G=[(i+j/2,j*math.sqrt(3)/2) for i in range(4) for j in range(4)]
    else:
        f=(math.sqrt(5)+1)/2; b=[(math.cos(2*math.pi*k/5),math.sin(2*math.pi*k/5)) for k in range(5)]
        G=[(0,0)]+b+[(f*x,f*y) for x,y in b]+[(-x/f,-y/f) for x,y in b]+[(-x,-y) for x,y in b]
    a=random.choice([0,math.pi/2,math.pi/4,math.pi/3,math.pi/6,math.pi/5,math.pi/10]); L=random.uniform(9,30)
    c=random.choice(G); return G,(c[0]+L*math.cos(a),c[1]+L*math.sin(a))
def pattern(N,z):
    m=[(p[0]-z[0],p[1]-z[1]) for p in N]; r=[math.hypot(*p) for p in m]; b=math.atan2(m[0][1],m[0][0])
    an=[(math.atan2(y,x)-b+math.pi)%(2*math.pi)-math.pi for x,y in m]
    cls={}
    for i,x in enumerate(r):
        for y in cls:
            if abs(x-y)<1e-9: cls[y].append(i); break
        else: cls[x]=[i]
    C=sorted(cls.values(),key=lambda l:-len(l))
    if len(C[0])>3: return None
    o=[i for l in C for i in sorted(l,key=lambda i:an[i])]; n=len(N); P=[m[i] for i in o]
    D=[math.dist(P[a],P[b]) for a,b in it.combinations(range(n),2)]
    if min(D)<1e-6 or max(D)>=min(r): return None
    v=[]; vals=[]
    for x in D:
        for j,y in enumerate(vals):
            if abs(x-y)<1e-9: v.append(j); break
        else: v.append(len(vals)); vals.append(x)
    s=sorted(vals)
    if any(b-a<1e-6 for a,b in zip(s,s[1:])): return None
    A=[an[i] for i in o]; lt=lambda a,b:A[a]<A[b]-1e-10
    return tuple(map(len,C)),v,lt
E_={}; L_={}; nt=0; viol=0; lemviol=0; al=set(ap); subs=0; seen=set(); alv=0
while nt<int(sys.argv[2]):
    G,z=sample(); N=random.sample(G,8); q=pattern(N,z)
    if q is None: continue
    sz,v,lt=q; nt+=1
    if len(set(v))==28: continue
    if sz not in E_:
        E_[sz]=e=Enc(sz,tame=False); L_[sz]=[x for l,c in lp for x in images(l,c,e)] if len(sz)<=5 else []
    e=E_[sz]; M=set()
    for (i,j),x in e.ev.items():
        if v[i]==v[j]: M.add(x)
    for (a,b),x in e.lt.items():
        if lt(a,b): M.add(x)
    tr=lambda c: any((l in M) if l>0 else (-l not in M) for l in c)
    viol+=sum(not tr(c) for c in e.C); lemviol+=sum(not tr(c) for c in L_[sz])
    pr=dict(zip(e.pairs,v)); 
    for p in range(8): pr[p,8]=100+e.cl[p]
    for m in(5,6):
        for Q in it.combinations(range(9),m):
            c=alg.relabel([pr[x] for x in it.combinations(Q,2)])
            if max(c)>5: continue
            if (c,m,Q[-1]==8) in seen: continue
            seen.add((c,m,Q[-1]==8)); c=alg.canon(c,m,Q[-1]==8); subs+=1
            if (c,m,Q[-1]==8) in al: alv+=1
            elif m==5 and max(c)<4 and run.test(c,m,Q[-1]==8,3)[1] is True: alv+=1
print('true 8-sets',nt,'class types',len(E_),'rule violations',viol,'linear-lemma violations',lemviol,'5/6-subpatterns',subs,'wrongly refuted',alv,flush=True)
rng=np.random.default_rng(3)
def attack(c,m,big,starts,gap=1e-5):
    pr=list(it.combinations(range(m),2)); a=np.array([p for p,_ in pr]); b=np.array([q for _,q in pr]); c=np.array(c)
    rep={}; I=[];J=[]
    for i,x in enumerate(c):
        if x in rep: I.append(i);J.append(rep[x])
        else: rep[x]=i
    rp=list(rep.values()); zi=[i for i in range(len(pr)) if big and b[i]==m-1]; oi=[i for i in range(len(pr)) if not(big and b[i]==m-1)]
    def D(X):
        X=X.reshape(m,2); return ((X[a]-X[b])**2).sum(1)
    def f(X):
        d=D(X); s=d[oi].mean(); return np.append((d[I]-d[J])/s,s-1)
    for _ in range(starts):
        X=rng.normal(size=2*m)
        if big: X[-2:]=rng.normal(size=2); X[-2:]*=rng.uniform(2,8)/np.linalg.norm(X[-2:])
        r=least_squares(f,X,method='trf' if len(I)+1<2*m else 'lm',max_nfev=300,xtol=1e-15,ftol=1e-15,gtol=1e-15)
        if r.cost>1e-24: continue
        d=D(r.x); q=np.sort(d[rp])
        if q[0]<gap or np.diff(q).min()<gap: continue
        if big and d[zi].min()<=d[oi].max()+1e-9: continue
        return r.x.reshape(m,2)
    return None
t=time.time(); k=hit=0
for c,m,big in ap:
    if time.time()-t>float(sys.argv[3]): break
    k+=1; x=attack(c,m,big,25)
    if x is not None: hit+=1; print('REALISED',c,m,big,x.tolist())
P5=(0,1,1,0,0,1,1,0,1,0); ctl=attack(P5,5,False,25) is not None
print('impossible patterns attacked',k,'of',len(ap),'realised',hit,'; control: regular pentagon found',ctl,'seconds',round(time.time()-T0))
bad=viol+lemviol+alv+hit+(not ctl)
print('RESULT controls:','no violation' if not bad else 'PROBLEMS %d'%bad); sys.exit(bad>0)
