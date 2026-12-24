# usage: generic_count.py T0,T1,...   (after special.py)
# Number of points in the generic family (non-real ones included), computed at two unrelated angles, which must agree.
import sys,pickle,math
import numpy as np
from itertools import combinations
key=sys.argv[1]
T,atoms,cov,sp=pickle.load(open('sp_%s.pkl'%key,'rb'));L=max(T);m=L/2;n=len(atoms)
sincf=lambda x: math.sin(x)/x if abs(x)>1e-9 else 1.0
# ---------- floats (complex allowed): generic names
def baseF(k,t): a=k-m;return (-a*math.sin(a*t/2)*sincf(a*t/2),a*sincf(a*t))
def interF(a,b,t):
    if a[0]=='A':a,b=b,a
    if a[0]=='A':return None
    _,i,d=a;r=d*sincf(d*t/2)
    if b[0]=='A':
        bb=b[1]/2-m;de=(i-b[1]/2)*sincf((i-b[1]/2)*t);p=baseF(i,t);sn,cs=math.sin(bb*t),math.cos(bb*t)
        return (p[0]+de*sn,p[1]-de*cs),(cs,sn),r*r-de*de
    _,j,e=b
    if i==j:return None
    if j<i:i,j,d,e=j,i,e,d;r=d*sincf(d*t/2)
    r2=e*sincf(e*t/2);dd=(j-i)*sincf((j-i)*t/2);bb=(i+j)/2-m;al=(dd*dd+r*r-r2*r2)/(2*dd);p=baseF(i,t);sn,cs=math.sin(bb*t),math.cos(bb*t)
    return (p[0]-al*sn,p[1]+al*cs),(cs,sn),r*r-al*al
def residF(W,t):
    o=[]
    for a in atoms:
        if a[0]=='A': bb=a[1]/2-m;o.append(-bb*sincf(bb*t)-math.sin(bb*t)*W[0]+math.cos(bb*t)*W[1])
        else: p=baseF(a[1],t);o.append((W[0]-p[0])**2+(W[1]-p[1])**2-(a[2]*sincf(a[2]*t/2))**2)
    return np.array(o)
def names(t):
    import cmath
    out=[]
    for a,b in combinations(range(n),2):
        q=interF(atoms[a],atoms[b],t)
        if q is None:continue
        for sg in(1,-1):
            h=sg*cmath.sqrt(q[2]);W=(q[0][0]+h*q[1][0],q[0][1]+h*q[1][1]);hit=np.abs(residF(W,t))<1e-8
            if not all(any(hit[k] for k in c) for c in cov):continue
            if any(abs(W[0]-p[0])+abs(W[1]-p[1])<1e-7 for p in [baseF(k,t) for k in T]) or abs(1+t*W[0])+abs(t*W[1])<1e-7: continue
            if all(abs(W[0]-v[0])+abs(W[1]-v[1])>1e-7 for v,_ in out): out.append((W,frozenset(np.nonzero(hit)[0].tolist())))
    return out
def famkey(o):
    d={}
    for W,A in o:d[A]=d.get(A,0)+1
    return d
f1=famkey(names(math.pi/L*0.6180339));f2=famkey(names(math.pi/L*0.3819123));assert f1==f2,(len(f1),len(f2))
for A,c in f1.items(): assert c<=2
NAMES=[(A,s) for A,c in f1.items() for s in range(c)];print(key,'generic names',len(NAMES),'rational',sum(c==1 for c in f1.values()),'pencil pairs',sum(c==2 for c in f1.values()),flush=True)

c={};fr=0
for A,k in f1.items():
    h=[atoms[x][1] for x in A if atoms[x][0]=='A']
    if h: c[h[0]]=c.get(h[0],0)+k
    else: fr+=k
print('generic with line cap',fr+sum(min(k,1 if s%2==0 and s//2 in T else 2) for s,k in c.items()),fr,c)
