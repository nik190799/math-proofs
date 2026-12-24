# independent float test: random 4 equalities from different four-sets, Newton on (z,z') in R^4, keep pairs that pass all 15 four-sets; compare with list/families
import numpy as np,itertools,pickle,time,collections,sys
rng=np.random.default_rng(int(sys.argv[1]));K=np.exp(2j*np.pi*np.arange(5)/5);phi=(1+5**.5)/2
Q=np.array([[k.real,k.imag] for k in K]+[[0,0]]);fs=[(i,j) for i,j in itertools.combinations(range(6),2)]
pr=list(itertools.combinations(range(4),2));eqp=list(itertools.combinations(range(6),2))
E=pickle.load(open('isoedges.pkl','rb'));A=np.array([[a.real,a.imag,b.real,b.imag] for a,b in E]);A=np.vstack([A,A[:,[2,3,0,1]]])
from scipy.spatial import cKDTree
tree=cKDTree(A);B=20000;t0=time.time();cnt=collections.Counter();hit=set();miss=[]
def sq(X):  # B x15x6 squared distances
    n=len(X);pts=np.empty((n,15,4,2));pts[:,:,0]=X[:,None,:2];pts[:,:,1]=X[:,None,2:]
    for k,(i,j) in enumerate(fs):pts[:,k,2]=Q[i];pts[:,k,3]=Q[j]
    return pts,np.stack([((pts[:,:,a]-pts[:,:,b])**2).sum(-1) for a,b in pr],-1)
while time.time()-t0<float(sys.argv[2]):
    X=rng.uniform(-2.6,2.6,(B,4));c=np.argsort(rng.random((B,15)),1)[:,:4];e=np.array(eqp)[rng.integers(0,15,(B,4))]
    ip=np.array(pr);r=np.arange(B)[:,None]
    for it in range(25):
        pts,d=sq(X);F=d[r,c,e[:,:,0]]-d[r,c,e[:,:,1]];J=np.zeros((B,4,4))
        for sg,w in((1,0),(-1,1)):
            a=ip[e[:,:,w]];pa=pts[r,c,a[:,:,0]];pb=pts[r,c,a[:,:,1]];df=2*(pa-pb)*sg
            for s in(0,1):J[:,:,2*s:2*s+2]+=df*((a[:,:,0]==s)*1.-(a[:,:,1]==s)*1.)[:,:,None]
        J=np.nan_to_num(J)+1e-12*rng.standard_normal(J.shape);J[np.abs(np.linalg.det(J))<1e-200]+=np.eye(4);dX=np.linalg.solve(J,np.nan_to_num(F)[:,:,None])[:,:,0];n=np.linalg.norm(dX,axis=1,keepdims=True);X=X-dX*np.minimum(1,1/np.maximum(n,1e-300))
        X=np.nan_to_num(np.clip(X,-50,50))
    ok=np.linalg.norm(dX,axis=1)<1e-11;X=X[ok]
    if not len(X):continue
    _,d=sq(X);ds=np.sort(d,-1);ok=(np.diff(ds,axis=-1).min(-1)<1e-9).all(1);X=X[ok]
    for x in X:
        z,y=complex(*x[:2]),complex(*x[2:])
        if abs(z-y)<1e-5 or min(min(abs(K-u)) for u in(z,y))<1e-5 or min(abs(z),abs(y))<1e-5:cnt['degenerate']+=1;continue
        q,i=tree.query(x)
        if q<1e-6:cnt['listed']+=1;hit.add(i);continue
        o=[z*k for k in K]+[z.conjugate()*k for k in K];m=[i for i in range(10) if abs(o[i]-y)<1e-6]
        cnt['same orbit' if m else 'MISSING']+=1
        if not m:miss.append((z,y))
print(cnt,'distinct listed pairs hit',len(hit),'of',len(A));print(miss[:10])
