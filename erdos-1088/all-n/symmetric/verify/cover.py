# COVER TEST: is every honest triple of k-gons inside some chart of charts.py (parameters in the ranges, constraints >=0, outside the skipped holes)?
# The atlas is read from charts.py itself (code before the run loop); the inverse maps here are separate and are checked by evaluating the chart's ring polynomials.
# Gaps and sizes log-uniform 1e-9..1 plus extra weight on .01...3 (the chart borders); all corner patterns must occur.
# CONTROL inside each run: for every chart, the number of triples covered by NO OTHER chart; if it is 0 a dropped chart would go unseen -> exit 1.
# usage: cover.py charts.py k N seed [drop=exact name of a chart to leave out]      exit 0 only if nothing is uncovered and every control is positive
import sys,re,math,itertools,collections,numpy as np
src,k,N,seed=sys.argv[1],int(sys.argv[2]),int(float(sys.argv[3])),int(sys.argv[4]); drop=sys.argv[5] if len(sys.argv)>5 else None
code=open(src).read(); code=code[code.index("import sys,subprocess,math,time,re\ndef arg"):code.index("# k=6: the 25-point set")]
sys.argv=['charts.py','box','5',str(k)]; G={}; exec(code,G); AT={c.name:c for c in G['ATLAS'] if not(drop and drop==c.name)}
g=np.random.default_rng(seed); w=2*math.pi/k; TT=math.tan(math.pi/k); cst=dict(T=TT,C1=math.cos(w),S1=math.sin(w))
ev={}
def E(s,x):
    if s not in ev: ev[s]=compile(s,s,'eval')
    return eval(ev[s],{**cst,**dict(zip("abcdef",x))})
def red(z,to=0.): # representative of ring z with arg nearest to arg 'to'
    return z*np.exp(-1j*w*np.round((np.angle(z)-to)/w))
def near(z,p):    # representative nearest to the point p
    best=z*1; 
    for j in range(k):
        y=z*np.exp(1j*w*j); best=np.where(abs(y-p)<abs(best-p),y,best)
    return best
def params(P,Q,R):
    B=red(Q/P); C=red(R/P); re,im=np.real,np.imag; o={}
    o['main']=(re(B),im(B),re(C),im(C)); o['C~0']=(re(B),im(B),re(C),im(C)/re(C))
    d=near(C,B)-B; x1=near(B,1)-1; 
    for t in 'xy':
        u=lambda z:(re(z),im(z)/re(z)) if t=='x' else (im(z),re(z)/im(z))
        o['C~B.'+t]=(re(B),im(B))+u(d); o['B~A.'+t]=(re(C),im(C))+u(x1)
        a=re(B); o['B,C~0,C~B.'+t]=(a,im(B)/a)+u(d/a)
        s,m=u(x1); z=near(C,1)-1; o['A,B,C.'+t]=(s,m,re(z)/s,im(z)/s)
        for t2 in 'xy': 
            q,m2=(re(z),im(z)/re(z)) if t2=='x' else (im(z),re(z)/im(z)); o['A,B,C.C~A.'+t+t2]=(s,m,q/s,m2)
    a=re(B); o['B,C~0']=(a,im(B)/a,re(C)/a,im(C)/a); o['B,C~0,C<<B']=(a,im(B)/a,re(C)/a,im(C)/re(C))
    y,b=re(C),im(C)/re(C); p,m=re(x1),im(x1)/re(x1)
    o['B~A rad,C~0.small1']=(y,b,p/y,m); o['B~A rad,C~0.small2']=(p,b,y/p,m)
    t=np.tan(np.angle(B)/2); lam=1-1j*t; e=1-re(B*lam); C2=red(C*lam); s,b=re(C2),im(C2)/re(C2); h=e/t
    o['C~0,|B|=|A|.e<s']=(s,b,e/s,t); o['C~0,|B|=|A|.s<e']=(e,b,s/e,t)
    o['B~A tan,C~0.t<s']=(s,b,t/s,h); o['B~A tan,C~0.s<t']=(t,b,s/t,h)
    o['B~A tan,C~0,|B|=|A|.e<s']=(s/t,b,h*t/s,t); o['B~A tan,C~0,|B|=|A|.s<e']=(h,b,s/t/h,t)
    return o
names=list(AT); only1=collections.Counter(); badfw=0
def covered(Z):
    global badfw
    n=len(Z); cov=np.zeros((n,len(names)),bool)
    for pm in itertools.permutations(range(3)):
        o=params(*(Z[:,j] for j in pm))
        for nm,x in o.items():
            if nm not in AT: continue
            ch=AT[nm]; ok=np.ones(n,bool)
            for v,(lo,hi) in zip(x,ch.v): ok&=(v>=lo)&(v<=hi)
            ix=np.nonzero(ok)[0]
            if len(ix)==0: continue
            x=[np.broadcast_to(v,(n,))[ix] for v in x]; ok=np.ones(len(ix),bool)
            for q in ch.c: ok&=E(q,x)>=-1e-13
            for q,dl in ch.H: ok&=~np.all([abs(E(p,x)+0*x[0])<=dl for p in q],axis=0)
            r=[E(a,x)+1j*E(b,x) for a,b in ch.r]; P,Q,R=[Z[ix,j] for j in pm]   # forward check
            err=sum(abs((r[i]/r[0]/(y/P))**k-1) for i,y in ((1,Q),(2,R))); bf=ok&~(err<1e-5); badfw+=bf.sum(); ok&=~bf
            cov[ix[ok],names.index(nm)]=True
    one=cov.sum(1)==1
    for j,nm in enumerate(names): only1[nm]+=int((one&cov[:,j]).sum())
    return cov.any(1)
PAT=collections.Counter()
def patterns(Z):  # corner pattern at two scales: which sizes are small, which pairs are close, equal radii (relative)
    a=-np.sort(-abs(Z),1); Z=np.take_along_axis(Z,np.argsort(-abs(Z),1),1); d=lambda i,j: np.min([abs(Z[:,i]-Z[:,j]*np.exp(1j*w*q)) for q in range(k)],0)/a[:,min(i,j)]
    for e in (3e-2,1e-4):
        b=[a[:,1]/a[:,0]<e,a[:,2]/a[:,1]<e,d(0,1)<e,d(0,2)<e,d(1,2)<e,abs(a[:,1]/a[:,0]-1)<e]; u,c=np.unique(sum(v*2**i for i,v in enumerate(b)),return_counts=True)
        for q,m in zip(u,c): PAT[e,int(q)]+=int(m)
#      bits: 1 B<<A, 2 C<<B, 4 A~B, 8 A~C, 16 B~C, 32 |B|=|A|
NEED={0:'bulk',1:'B,C~0',2:'C~0',3:'C<<B<<A',4+32:'A~B',16:'B~C',16+1:'B~C~0',2+32:'C~0,|B|=|A|',4+32+2:'A~B,C~0',4+8+16+32:'A~B~C',8+32:'A~C',32:'|B|=|A|',16+32:'B~C,|B|=|A|'}
def gen(n):
    U=lambda:g.random(n); L=lambda a=1e-9,b=1.:np.exp(np.log(a)+U()*np.log(b/a)); pick=lambda *c:np.choose(g.integers(0,len(c),n),c)
    edge=lambda: math.pi/k*g.integers(0,2*k,n)
    ang=lambda: pick(2*math.pi*U(),edge(),edge()+L()*g.choice([-1,1],n),w*g.integers(0,k,n)+.15*(U()-.5),edge()+.15*(U()-.5)); 
    A=np.exp(1j*ang())
    def new(prev):
        q=pick(*prev); r=abs(q); e=pick(L(),L(.01,.3),.2*U()); rt=np.exp(1j*w*g.integers(0,k,n))
        return pick(U()*np.exp(1j*ang()), e*np.exp(1j*ang()), e*r*np.exp(1j*ang()), q*rt+e*r*np.exp(1j*ang()), r*np.exp(1j*ang()), (r*(1+e*g.choice([-1,1],n)))*np.exp(1j*ang()), (q+e*r*(1j*q/r)*np.exp(1j*L(1e-9,1.)))*rt)
    B=new([A]); C=new([A,B]); return np.stack([A,B,C],1)
tot=0;miss=[]
with np.errstate(all='ignore'):
    while tot<N:
        Z=gen(100000); d=[abs((Z[:,i]/Z[:,j])**k-1) for i,j in((0,1),(0,2),(1,2))]; Z=Z[(np.min(d,0)>1e-12)&(abs(Z).min(1)>1e-14)]; c=covered(Z); patterns(Z); tot+=len(Z); miss+=list(Z[~c])
print(f"k={k} triples {tot}  NOT COVERED {len(miss)}  forward-map errors {badfw}")
weak=[q for q in names if only1[q]==0]; low=[(e,v) for e in (3e-2,1e-4) for q,v in NEED.items() if PAT[e,q]<50]
print("  control: triples covered by this chart alone:",dict(only1)); print("  charts whose loss would not be seen:",weak,"  corner patterns with < 50 triples:",low)
for z in miss[:6]:
    z=sorted(z,key=lambda v:-abs(v)); B,C=[complex(red(np.array(v/z[0]))) for v in z[1:]]; dd=complex(near(np.array(C),B))-B; print("  B=%.5f%+.5fi C=%.5f%+.5fi nearest C-B=%.5f%+.5fi"%(B.real,B.imag,C.real,C.imag,dd.real,dd.imag))
sys.exit(bool(miss or badfw or weak or low))
