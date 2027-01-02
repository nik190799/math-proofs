# lattice_test.py SEED SECONDS [dropped-type]: real sets of points of S within .02 of a lattice point P (Newton search) against the list of Lemma 21 (lattice.py). A third argument removes all multisets with this type from the list (damaged version). exit 1 if a real set is not in the list
import numpy as np,itertools,math,random,sys,time
from collections import Counter,defaultdict
rng=np.random.default_rng(int(sys.argv[1]));random.seed(int(sys.argv[1]));TL=float(sys.argv[2])
A=range(5);GOOD=[T for T in itertools.combinations(A,3) if len({T[1]-T[0],T[2]-T[1],T[2]-T[0]})==3]
Pl=[(1,-1),(1,1),(1,3),(1,5),(2,0),(2,2),(2,4),(3,1),(3,3)]
import os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','src'));import lattice
DAM=sys.argv[3] if len(sys.argv)>3 else None;O=defaultdict(dict)
def model(j,x2,ty):
    if not O[j,x2]:
        for k in lattice.Cl(j,x2,.02).options(sorted(t.replace('c','C') for t in ty),12):
            f=frozenset(t.replace('C','c') for t in k)
            if DAM not in f:O[j,x2][f]=max(O[j,x2].get(f,0),len(k))
    return O[j,x2]
def d2(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2
def nofive(Y):
    V=[(float(t),0.) for t in A]+[tuple(y) for y in Y];n=len(V);D={}
    for i,j in itertools.combinations(range(n),2):D[i,j]=d2(V[i],V[j])
    for c in itertools.combinations(range(n),5):
        if c[-1]<5:continue
        s=sorted(D[p] for p in itertools.combinations(c,2))
        if all(b-a>1e-10*b for a,b in zip(s,s[1:])):return False
    return True
stat=defaultdict(Counter);viol=0;t0=time.time();tries=0
while time.time()-t0<TL:
    j,x2=random.choice(Pl);P=np.array([x2/2,j*math.sqrt(3)/2]);R=[(x2-2*t)**2+3*j*j for t in A];cen=[np.array([t,0.]) for t in A]
    ty=['N']+['c%d'%t for t in A if R[t] in(4,16,36,64)]
    if x2 in(1,2,6,7):ty.append('L')
    if len(ty)>2 and x2 not in(3,4,5):ty.append('X')
    n=random.choice([2,3,3,4,4,5]);T=sorted(random.choice(ty) for _ in range(n))
    if T.count('X')>1:continue
    def sp(t,q):
        D={4*(a-b)**2 for a,b in itertools.combinations(q,2)}
        if t=='X':return len({R[a] for a in q}|D)<6
        if t=='L':return len({R[a] for a in q})<3
        if t[0]=='c':return int(t[1]) in q and R[int(t[1])] in D
        return False
    pr=[(a,b) for a in A for b in A if R[a]==R[b]];eqs=[];ok=True
    for a,b in itertools.combinations(range(n),2):
        U=[q for q in GOOD if not sp(T[a],q) and not sp(T[b],q)];e=[]
        for q in random.sample(U,len(U)):
            if any(x in q and y in q for x,y in e):continue
            c=[(x,y) for x,y in pr if x in q and y in q and all(x!=u and y!=w for u,w in e) and not(x==y and any(u==w for u,w in e))]
            if not c:ok=False;break
            e.append(random.choice(c))
        if not ok:break
        eqs+=[(a,x,b,y) for x,y in e]
    if not ok:continue
    tries+=1
    s=10**rng.uniform(-3.5,-1.8);v=rng.normal(size=(n,2));v*=s/np.linalg.norm(v)
    def F(v):
        Y=P+v;r=[];J=[]
        def g(i,t):
            w=Y[i]-cen[t];d=np.linalg.norm(w);z=np.zeros(2*n);z[2*i:2*i+2]=w/d;return d,z
        for a,x,b,y in eqs:
            p,q=g(a,x),g(b,y);r.append(p[0]-q[0]);J.append(p[1]-q[1])
        for i,t in enumerate(T):
            if t=='X':
                for k in(0,1):z=np.zeros(2*n);z[2*i+k]=1;r.append(v[i,k]);J.append(z)
            elif t=='L':z=np.zeros(2*n);z[2*i]=1;r.append(v[i,0]);J.append(z)
            elif t[0]=='c':
                p=g(i,int(t[1]));r.append(p[0]-math.sqrt(R[int(t[1])])/2);J.append(p[1])
        return np.array(r),np.array(J)
    good=False
    for it in range(30):
        r,J=F(v)
        if len(r)==0:good=True;break
        r=np.append(r,[(np.sum(v*v)-s*s)/s]);J=np.vstack([J,2*v.reshape(-1)/s])
        if np.max(abs(r))<3e-15:good=True;break
        v=v-np.linalg.lstsq(J,r,rcond=1e-11)[0].reshape(n,2)
        if np.linalg.norm(v)>1:break
    if not good:continue
    if min(np.linalg.norm(v[a]-v[b]) for a,b in itertools.combinations(range(n),2))<s*1e-4:continue
    # exact types?
    Y=P+v;bad=False
    for i,t in enumerate(T):
        tt=[('c%d'%c) for c in A if R[c] in(4,16,36,64) and abs(np.linalg.norm(Y[i]-cen[c])-math.sqrt(R[c])/2)<1e-12]+(['L'] if x2 in range(1,8) and abs(v[i,0])<1e-12 else [])
        if (t=='N' and tt) or (t[0]in'cL' and tt!=[t]):bad=True
    if bad or max(np.linalg.norm(v,axis=1))>.02 or not nofive(Y):continue
    stat[j,x2][tuple(T)]+=1
    o=model(j,x2,ty).get(frozenset(T),0)
    if o<n:viol+=1;print('VIOLATION',j,x2,T,o,v.tolist()) if viol<5 else None
# the exact check posdef(M,c): |MV|>c|V| for all V; compared with the smallest singular value of random matrices
for it in range(300):
    n=int(rng.integers(2,13));M=rng.uniform(-1,1,size=(n+int(rng.integers(0,8)),n));S=np.linalg.svd(M)[1][-1]
    if not lattice.posdef(list(M),S*.999-1e-9) or lattice.posdef(list(M),S*1.001+1e-9):viol+=1;print('POSDEF',n,S)
print('tries',tries,'multisets found',sum(map(len,stat.values())),'largest',max(len(t) for v in stat.values() for t in v),'violations',viol);sys.exit(viol>0)
