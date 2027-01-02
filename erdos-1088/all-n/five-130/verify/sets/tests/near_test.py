# near.py-test: near_test.py SET SEED SECONDS [cap-d]: looks for real sets of points of S in one disc D(m) (Newton search with random types and random equalities) and compares them with the caps of Lemmas 1, 3, 4, 6, 7, 8.
# "no good five" is tested on all five-point sets with at least one new point. A fourth argument d lowers all caps by d (damaged version: must be violated). exit 1 if a cap is violated
import numpy as np,itertools,math,random,sys,time
from collections import Counter,defaultdict
AA=[int(c) for c in sys.argv[1]];seed=int(sys.argv[2]);TL=float(sys.argv[3]);random.seed(seed);rng=np.random.default_rng(seed)
DA={abs(a-b) for a in AA for b in AA if a!=b};GOOD=[T for T in itertools.combinations(AA,3) if len({T[1]-T[0],T[2]-T[1],T[2]-T[0]})==3];LINES={(a+b)/2 for a,b in itertools.combinations(AA,2)}
def d(a,b):return math.hypot(a[0]-b[0],a[1]-b[1])
def nofive(Y):
    V=[(float(t),0.) for t in AA]+[tuple(y) for y in Y];n=len(V);D={p:d(V[p[0]],V[p[1]])**2 for p in itertools.combinations(range(n),2)}
    for c in itertools.combinations(range(n),5):
        if c[-1]<5:continue
        s=sorted(D[p] for p in itertools.combinations(c,2))
        if all(b-a>1e-9*b for a,b in zip(s,s[1:])):return False
    return True
ms=[m/2 for m in range(-2*AA[4],4*AA[4]+1)]
DAM=int(sys.argv[4]) if len(sys.argv)>4 else 0
best=defaultdict(dict);t0=time.time();tr=0
while time.time()-t0<TL:
    m=random.choice(ms);M=np.array([m,0.]);ty=['N']+['c%d'%c for c in AA if c!=m and abs(c-m) in DA]
    if m in LINES:ty.append('L')
    n=random.choice([2,3,3,4]);T=sorted(random.choice(ty) for _ in range(n)) if random.random()<.6 else [random.choice(ty)]*n
    mir=[random.random()<.4 for _ in range(n)] # point i together with its mirror image
    # eq: (kind) distances as pairs of refs ; ref: ('y',i,sg) or ('a',t)
    pts=[('y',i,1) for i in range(n)]+[('y',i,-1) for i in range(n) if mir[i]]
    eqs=[];tried=0
    for a,b in itertools.combinations(pts,2):
        if a[1]==b[1]:continue
        for q in random.sample(GOOD,len(GOOD)):
            def sp(t):
                t=T[t]
                if t=='L':return any(2*m-x in q and x!=m for x in q)
                return t[0]=='c' and int(t[1]) in q and abs(m-int(t[1])) in {abs(x-y) for x in q for y in q}
            if sp(a[1]) or sp(b[1]):continue
            c=[((a,('a',x)),(b,('a',y))) for x in q for y in q if abs(x-m)==abs(y-m)]
            if m in q:c+=[((a,b),(a,('a',m))),((a,b),(b,('a',m)))]
            def same(e,f):return e==f
            if any(e in eqs for e in c):continue
            if not c:continue
            eqs.append(random.choice(c))
    tr+=1;s=.1*10**rng.uniform(-1.2,0);v=rng.normal(size=(n,2));
    for i,t in enumerate(T):
        if t!='N' and random.random()<.9:v[i,0]*=.01
    v*=s/np.linalg.norm(v)
    def co(r,v):return (M+v[r[1]]*np.array([1,r[2]])) if r[0]=='y' else np.array([float(r[1]),0.])
    def dist(e,v):
        w=co(e[0],v)-co(e[1],v);D=np.linalg.norm(w);z=np.zeros(2*n)
        for r,sg in((e[0],1),(e[1],-1)):
            if r[0]=='y':z[2*r[1]]+=sg*w[0]/D;z[2*r[1]+1]+=sg*w[1]/D*r[2]
        return D,z
    good=False
    try:
        for it in range(40):
            r=[];J=[]
            for e,f in eqs:p,q=dist(e,v),dist(f,v);r.append(p[0]-q[0]);J.append(p[1]-q[1])
            for i,t in enumerate(T):
                if t=='L':z=np.zeros(2*n);z[2*i]=1;r.append(v[i,0]);J.append(z)
                elif t[0]=='c':p=dist((('y',i,1),('a',int(t[1]))),v);r.append(p[0]-abs(m-int(t[1])));J.append(p[1])
            r.append((np.sum(v*v)-s*s)/s);J.append(2*v.reshape(-1)/s);r=np.array(r)
            if np.max(abs(r))<2e-15:good=True;break
            v=v-np.linalg.lstsq(np.array(J),r,rcond=1e-10)[0].reshape(n,2)
            if not np.linalg.norm(v)<1:break
    except Exception:continue
    if not good or min(abs(v[:,1]))<1e-5*s or max(np.linalg.norm(v,axis=1))>.125:continue
    Y=[co(p,v) for p in pts]
    if min(d(a,b) for a,b in itertools.combinations(Y,2))<1e-4*s if len(Y)>1 else False:continue
    bad=False;tc=Counter()
    for p in pts:
        y=Y[pts.index(p)];tt=['c%d'%c for c in AA if c!=m and abs(c-m) in DA and abs(d(y,(c,0))-abs(c-m))<1e-12]+(['L'] if m in LINES and abs(y[0]-m)<1e-12 else [])
        t=T[p[1]];bad|=(tt!=([] if t=='N' else [t]));tc[t]+=1
    if bad or not nofive(Y):continue
    k=tuple(sorted(tc.items()));best[m].setdefault(k,np.round(Y,6).tolist())

import os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','src'))
import near,circles
from fractions import Fraction as Fr
A=[Fr(x) for x in AA];TR=near.goods(A);v=0;top=0
for m in sorted(best):
    mm=Fr(m);dc=near.disccap(A,mm);st=near.strong(A,mm)
    if AA==[0,1,2,3,4] and m in(1,2,3):dc=5
    tb=circles.table(A,mm,near.types(A,mm)[1:]) if mm.denominator==1 else {}
    for k,Y in best[m].items():
        c=dict(k);n=c.get('N',0)+(c.get('L',0) if mm not in A else 0);top=max(top,sum(c.values()));msg=[]
        if dc is not None and n>dc-DAM:msg.append('whole disc')
        if st and any(x>2-DAM for x in c.values()):msg.append('strong')
        cs=[t for t in c if t[0]=='c']
        for t in cs:
            g=mm in A and any(len({abs(x-mm),abs(y-mm),abs(x-y)})==3 for x in A for y in A if len({x,y,mm,Fr(int(t[1]))})==4)
            if c[t]>(2 if g else 4)-DAM:msg.append('end of circle '+t)
        if cs and tb and max(d(y,(m,0)) for y in Y)<=(.0625 if mm in A else .125) and sum(c[t] for t in cs)>tb[tuple(sorted(Fr(int(t[1])) for t in cs))]-DAM:msg.append('several circles')
        ks=[(None if t=='N' else 'L' if t=='L' else Fr(int(t[1]))) for t in c]
        msg+=['types %s %s exclude one another'%p for p in itertools.combinations(ks,2) if near.only_mirror(TR,mm,*p)]
        if msg:v+=1;print('VIOLATED m',m,k,msg)
print(sys.argv[1],'tries',tr,'configurations',sum(map(len,best.values())),'largest',top,'violations',v);sys.exit(v>0)
