# order_test.py given NX MODEL STATE SEED N : tests Lemma 2 (lines X of NX) and Lemma 15 (i), (i'), (ii), (iii) (lines Y)
# order_test.py last ELEMENTS FORBIDDEN SEED N : tests Lemma 22
# Each of these statements says: for all points of certain types some five-point set has ten different distances. The test takes many random points of these types, and sorts them by their position to the special curves and to l.
# In each class there must be one five-point set in which the order of the ten distances is the same for all samples (an equality could only occur between two different orders).
# DAMAGE=1: statements that are not claimed are tested instead; then many of them must fail. exit 1 if a statement fails
import sys,json,random,os
import numpy as np
from itertools import combinations
from fractions import Fraction as F
DAM=os.environ.get("DAMAGE");mode=sys.argv[1];seed,N=int(sys.argv[-2]),int(sys.argv[-1]);rng=np.random.default_rng(seed);random.seed(seed);n=160
def near_pts(A,m,c,rho,tongue): # tongue: None: the whole disc; a list of sectors [pi u/32, pi (u+1)/32]: these sectors and the tongue (distance <= 1/16)
    r=rho*np.sqrt(rng.random(n));r[::4]=rho*(1-1e-9*rng.random(n)[::4]);s=rng.choice([-1,1],n)
    if c=="L":return np.stack([np.full(n,m),s*r],1)
    if c=="None":
        a=rng.random(n)*np.pi
        if tongue is not None:
            a=np.pi/2+(rng.random(n)*2-1)*np.pi/64;r=np.minimum(r,.0625);k=np.zeros(n,bool)
            if tongue:k=rng.random(n)<.6;r2=.125*np.sqrt(rng.random(n));a=np.where(k,(rng.choice(tongue,n)+rng.random(n))*np.pi/32,a);r=np.where(k,r2,r)
            return np.stack([m+r*np.cos(a),s*r*np.sin(a),np.where(k,1+np.floor(a*32/np.pi),0)],1)   # third column: number of the part
        return np.stack([m+r*np.cos(a),s*r*np.sin(a)],1)
    c=float(F(c));R=abs(m-c);a=2*np.arcsin(r/2/R);return np.stack([c+(m-c)*np.cos(a),s*R*np.sin(a)],1)
def holds(A,P,k): # P: list of arrays (n,2); k points of A are added
    w=max(A)-min(A);key=[p[:,2].astype(int)>>b&1>0 for p in P if p.shape[1]==3 for b in range(6)];P=[p[:,:2] for p in P]
    for p in P:
        D=np.stack([np.hypot(p[:,0]-t,p[:,1]) for t in A],1);key.append(p[:,1]>0)
        for i in range(len(A)):
            for d in range(1,int(w)+1):key.append(D[:,i]>d+1e-12);key.append(D[:,i]>d-1e-12)
            for j in range(i):key.append(D[:,i]>D[:,j]+1e-12);key.append(D[:,i]>D[:,j]-1e-12)
    key=np.stack(key,1);_,g=np.unique(key,axis=0,return_inverse=True);g=g.ravel();open_=set(range(g.max()+1))
    for T in combinations(A,k):
        Q=P+[np.tile([float(t),0.],(n,1)) for t in T];D=np.stack([np.hypot(*(a-b).T) for a,b in combinations(Q,2)],1);o=np.argsort(D,1);S=np.sort(D,1);ok=np.all(S[:,1:]-S[:,:-1]>1e-13*S[:,1:],1)
        for c in list(open_):
            i=np.where(g==c)[0]
            if ok[i].all() and (o[i]==o[i[0]]).all():open_.discard(c)
        if not open_:return True
    return False
bad=done=0
if mode=="given":
    NX,M,ST=sys.argv[2:5];M=json.load(open(M));A=[float(F(x)) for x in M["A"]];wide={(F(m),F(c)) for m,c in M["wide"]};units={F(m):list(u) for m,u in M["units"]};w=A[4];nx=[l.split() for l in open(NX)]
    sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','src'));import near
    st=set(near.strongs([F(int(a)) for a in A]))
    N_={int(q[1]):(F(q[2]),q[3]) for q in nx if q[0]=="N"};FAR={int(q[1]):q[3] for q in nx if q[0]=="FAR"};X=[(int(q[1]),int(q[2])) for q in nx if q[0]=="X" and int(q[1]) in N_ and int(q[2]) in N_];Y=[q for q in nx if q[0]=="Y"]
    if w==2*A[2] and A[1]+A[3]==w:units={m:sorted({*units.get(m,()),*(31-u for u in units.get(F(int(w))-m,()))}) for m in {*units,*(F(int(w))-m for m in units)}}
    def pts(i):
        m,c=N_[i];r=.125 if m in st or m not in A else .125 if c=="None" and m in units else .0625 if c=="None" or c!="L" and (m,F(c)) in wide else .016
        return near_pts(A,float(m),c,r,units.get(m,[]) if c=="None" and m in A else None)
    first={}
    st_=[l.split() for l in open(ST)][1:-1];st_=[q[1:] if q[0] in "IV" else q[3:] for q in st_ if q[0]!="W"];ids=[int(q[1]) for q in nx if q[0]=="I"];assert len(ids)==len(st_)
    for q,i in zip(st_,ids):first.setdefault(i,[]).append(q)
    cl=set(X);allp=[(a,b) for a,b in combinations(N_,2) if N_[a][0]!=N_[b][0]]
    for _ in range(N):
        p=random.choice(X) if not DAM else random.choice(allp)
        if DAM and p in cl:continue
        done+=1;bad+=not holds(A,[pts(p[0]),pts(p[1])],3)
    print(mode,"Lemma 2:",done,"couples,",bad,"fail");b0=bad
    for _ in range(N):
        q=random.choice(Y);v=random.choice(first[int(q[1])]);k=int(v[0]);b=[float(t) for t in v[10:14]]
        if k==0:continue    # cells of curves: the boxes are used for crossings and squares only
        y=np.stack([b[0]+(b[1]-b[0])*rng.random(n),b[2]+(b[3]-b[2])*rng.random(n)],1)
        if k==1:y[:]=[float(F(int(v[6]),int(v[7]))),float(F(int(v[8]),int(v[9])))**.5]
        K=int(q[2],16);kl=[i for i in N_ if K>>i&1];fl=[i for i in FAR if K>>i&1 and FAR[i]!="None"]
        if DAM:kl=[i for i in N_ if not K>>i&1];fl=[]
        if kl:i=random.choice(kl);done+=1;r=holds(A,[y,pts(i)],3);bad+=not r
        if fl:c=float(F(FAR[random.choice(fl)]));done+=1;bad+=not holds(A,[y,np.stack([np.full(n,c),rng.choice([-1,1],n)*500*10**(rng.random(n)*1.5)],1)],3)
        P=list(zip(q[4::2],q[5::2]))
        if P and not DAM:a,b=random.choice(P);done+=1;bad+=not holds(A,[y,pts(int(a)),pts(int(b))],2)
    print(mode,"Lemmas 2 and 15:",done,"statements,",bad,"fail")
else:
    A=[0.,1.,2.,3.,4.];E=[l.split() for l in open(sys.argv[2])];Fb=[list(map(int,l.split()[1:])) for l in open(sys.argv[3])]
    def pt(i):
        q=E[i]
        if q[0]=="S":return near_pts(A,int(q[2])/2,{"N":"None","L":"L"}.get(q[3],q[3][1:]),.125,None)
        j,x2,s,t=int(q[2]),int(q[3]),int(q[4]),q[5];P=np.array([x2/2,j*3**.5/2]);e=.02*np.sqrt(rng.random(n))
        if t=="X":z=np.tile(P,(n,1))
        elif t=="N":a=rng.random(n)*2*np.pi;z=P+np.stack([e*np.cos(a),e*np.sin(a)],1)
        elif t=="L":z=P+np.stack([0*e,e*rng.choice([-1,1],n)],1)
        else:
            c=int(t[1]);R=np.hypot(P[0]-c,P[1]);a=np.arctan2(P[1],P[0]-c)+e/R*rng.choice([-1,1],n);z=np.stack([c+R*np.cos(a),R*np.sin(a)],1)
        return z*[1,s]
    S={frozenset(f) for f in Fb};gr=lambda q:(q[0],q[2]) if q[0]=="S" else tuple(q[2:5])
    for _ in range(N):
        f=random.choice(Fb)
        if DAM:
            f=random.sample(range(len(E)),2)
            if frozenset(f) in S or gr(E[f[0]])==gr(E[f[1]]):continue
        done+=1;bad+=not holds(A,[pt(i) for i in f],5-len(f))
    print(mode,"Lemma 22:",done,"sets,",bad,"fail")
sys.exit(bad>0)
