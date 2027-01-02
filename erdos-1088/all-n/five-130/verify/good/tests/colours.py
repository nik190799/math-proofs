# Lemma 5: random circles and lines, random labels; the closure of a random point under the relations is ordered by abscissa; lower (or upper) neighbours are counted, and for one relation 2-colourability is checked.
import random,math
random.seed(3)
def rels(cfg,K,x):
    # neighbours (abscissas) of x on upper circle center 0 radius 1 (or line) under labels K
    line,pts=cfg;o=[]
    def dl(x,t): return (1+t*t-2*x*t) if not line else t*t+x*x   # |yt|^2 ; line: x = height
    for k in K:
        if k[0]=='r1':
            for t,u in((k[1],k[2]),(k[2],k[1])):
                d=dl(x,t)
                if line:
                    q=d-u*u
                    if q>1e-12:o.append(math.sqrt(q))
                elif u: o.append((1+u*u-d)/(2*u))
        else:
            if line:
                d=k[1]**2 if k[0]=='r3' else dl(x,k[1]); d=math.sqrt(d);o+= [x+d,x-d]
                if k[0]=='r2': o.append((x*x-k[1]**2*0+0)/(2*x) + (k[1]**2)/(2*x) if False else (x*x-k[1]**2)/(2*x))
            else:
                th=math.acos(x);ds=[k[1]] if k[0]=='r3' else [math.sqrt(dl(x,k[1]))]
                for d in ds:
                    if d<2:
                        a=2*math.asin(d/2);o+=[math.cos(z) for z in(th+a,th-a) if 0<z<math.pi]
                if k[0]=='r2': # |yz|=|zt|: bisector of y and t
                    t=k[1];y=(x,math.sqrt(1-x*x));nx,ny=y[0]-t,y[1];c=(1-t*t)/2;n=math.hypot(nx,ny);al=math.atan2(ny,nx)
                    if abs(c/n)<1:
                        b=math.acos(c/n);o+=[math.cos(z) for z in(al+b,al-b) if 0<math.atan2(math.sin(z),math.cos(z))]
    return [z for z in o if (z>1e-9 if line else abs(z)<1-1e-12) and abs(z-x)>1e-9]
bad=0;mx={}
for it in range(20000):
    line=random.random()<.3
    R=lambda:random.choice([random.uniform(-3,3),random.choice([-2,-1,1,2,.5,-.5])])
    K=[];q=1;n=random.choice([1,1,2,3]);single=None
    for _ in range(n):
        r=random.random()
        if r<.5:
            t,u=R(),R()
            if random.random()<.1:u=-t
            if abs(t-u)<1e-6 or (line and abs(abs(t)-abs(u))<1e-6): continue
            K.append(('r1',t,u));q+=1 if line or t*u>0 else 2;single=True
        elif r<.8:
            t=random.choice([1.,-1.,R()]);K.append(('r2',t));on=not line and abs(abs(t)-1)<1e-9;q+=1 if on else 4;single=on
        else: K.append(('r3',random.uniform(.05,1.9)));q+=1;single=True
    if not K: continue
    if len(K)==1 and single:q=2
    X=[random.uniform(.1,3) if line else random.uniform(-.99,.99)];
    i=0
    while i<len(X) and len(X)<60:
        for z in rels((line,0),K,X[i]):
            if all(abs(z-w)>1e-8 for w in X): X.append(z)
        i+=1
    X.sort()
    if len(X)>1 and min(b-a for a,b in zip(X,X[1:]))<1e-5: continue
    X.sort();A=[set() for _ in X]
    for i,x in enumerate(X):
        for z in rels((line,0),K,x):
            for j,w in enumerate(X):
                if abs(z-w)<1e-8 and i!=j:A[i].add(j);A[j].add(i)
    if len(K)==1 and single:
        c=[-1]*len(X);ok=True
        for s in range(len(X)):
            if c[s]<0:
                c[s]=0;st=[s]
                while st:
                    a=st.pop()
                    for b in A[a]:
                        if c[b]<0:c[b]=1-c[a];st.append(b)
                        elif c[b]==c[a]:ok=False
        if not ok:bad+=1;print('ODD',line,K)
    else:
        m=max(sum(j<i for j in A[i]) for i in range(len(X)));m2=max(sum(j>i for j in A[i]) for i in range(len(X)))
        if min(m,m2)+1>q:
            bad+=1
            if bad<9:print('COL',line,K,q,m,m2)
print('COLOURS: 20000 random labels, wrong %d'%bad)
