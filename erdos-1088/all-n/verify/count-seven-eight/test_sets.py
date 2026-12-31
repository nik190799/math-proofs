# Test of Section 6.10 on real sets of points with n' points, with n' in place of N wherever a formula contains N.   usage: test_sets.py seven.json (or eight.json)      needs the program models78 in the current folder
# For the true lines of the set: the sums (2) to (5), the bounds for points on a line and on a circle, each inequality (H_s), (J_s) alone; then the whole inequality E V(H) <= sum of y_j (c_j + L[f_j]) without (H_s), (J_s), whose right sides are large for small sets.
# E V(H) and the sum of Lemma 36 or 37 are estimated from 30000 random six-point subsets; the test allows four standard errors. For n = 8 the condition on f contains N; f is made larger where the number n' asks for it.
import sys,math,random,subprocess
from fractions import Fraction as F
from collections import Counter
from certificate import load,need,facts,last_step,star_rows,numbers,ON
z=load(sys.argv[1]); n=z['n']; ON_L,ON_C=ON[n]; SAMPLES=30000; rnd=random.Random(7)
def tri(c,R,skip=()): return [(3*a+c,3*b+c) for a in range(-9,10) for b in range(-9,10) if (q:=(3*a+c)**2+(3*a+c)*(3*b+c)+(3*b+c)**2)<=R and q not in skip]   # triangular lattice, coordinates times 3
hx=lambda p,q:(p[0]-q[0])**2+(p[0]-q[0])*(p[1]-q[1])+(p[1]-q[1])**2; xy_t=lambda p:(p[0]+p[1]/2,p[1]*3**.5/2)
def polygon(m):                          # regular polygon with centre; if m is divisible by 6, the side of the hexagon is the radius
    P=[-1]+list(range(m)); rad=m//6 if m%6==0 else -1
    return P,(lambda a,b:rad if a<0 or b<0 else min((a-b)%m,(b-a)%m)),(lambda a:(0.,0.) if a<0 else (math.cos(2*math.pi*a/m),math.sin(2*math.pi*a/m)))
S7=[('hexagonal disc, 61 points',tri(0,144),hx,xy_t),('regular 41-gon with centre',)+polygon(41),('regular 36-gon with centre',)+polygon(36),('hexagonal disc, 37 points',tri(0,81),hx,xy_t)]
S8=[('lattice set, 84 points',tri(1,219,(201,)),hx,xy_t),('regular 55-gon with centre',)+polygon(55),('regular 54-gon with centre',)+polygon(54),('hexagonal disc, 61 points',tri(0,144),hx,xy_t)]
S9=[('lattice set, 121 points, without the last step',tri(0,279),hx,xy_t)]      # this set is 9-free; whether it is 8-free is not used
rows=star_rows(z); met_all=set(); types_all=set(); names=sorted(a for a,_ in z['facts'])
for name,P,dist,xy in (S7 if n==7 else S8)+S9:
    N=len(P); X=[xy(p) for p in P]; pairs=[(i,j) for i in range(N) for j in range(i+1,N)]; C=len(pairs); D=[[dist(a,b) for b in P] for a in P]; free='without' not in name
    key=lambda u,v,c:(lambda s:(round(u*s,9)+0.,round(v*s,9)+0.,round(c*s,9)+0.))(-1 if (u<-1e-9 or (abs(u)<1e-9 and v<0)) else 1)      # a line: normal direction and offset
    mir=Counter(); lin=set()
    for i,j in pairs:
        (a,b),(c,d)=X[i],X[j]; u,v=c-a,d-b; h=math.hypot(u,v); u/=h; v/=h; mir[key(u,v,(a+c)/2*u+(b+d)/2*v)]+=1; lin.add(key(-v,u,-v*a+u*b))
    st=Counter()
    for q in set(mir)|lin: st[sum(abs(q[0]*a+q[1]*b-q[2])<1e-6 for a,b in X),mir.get(q,0)]+=1
    iso=sum(D[a][b]==D[a][c] for a in range(N) for b in range(N) if b!=a for c in range(b+1,N) if c!=a); L=lambda f:sum((c*f(m,k) for (m,k),c in st.items()),F(0))/C
    need(L(lambda m,k:k)==1==L(lambda m,k:F(m*(m-1),2)),'sums (2) and (3)'); need(L(lambda m,k:m*k)*C==iso,'sum (4)'); need(sum((m-3)*c for (m,k),c in st.items() if m>=2)<=-3,'inequality (5)')
    ml=max(m for m,_ in st); mc=max(max(Counter(D[a][b] for b in range(N) if b!=a).values()) for a in range(N)); need(ml<=ON_L and mc<=ON_C,'points on a line or a circle')
    T=facts(n,N,F(z['a0'])); bound=F(0)
    for a,y in z['facts']:
        d,c0,f=T[a]
        if a[0] in 'HJ': need(c0+L(f)>=0,name,a)
        else: bound+=F(y,2**40)*(c0+L(f))
    z2=dict(z); pen=[(m,F(0)) for m in z['types']]
    if free:
        if n==8:
            ix={m:i for i,m in enumerate(z['types'])}; z2['last']=[]
            for g in z['last']:
                g=dict(g); r7=(N-7)/(7*(N-6)); g['sb']=min(g['sb'],int(.9*r7**.5*2**16)); b=(g['sb']/2**16)**2; rh=[1+max(0,(7-j)**-.5-b**.5)**2/(r7-b) for j in range(4)]
                c=max(rh[l[6]]/sum((g['sf'][ix[m]]/2**16)**2 for m in l[:6]) for l in rows); g['sf']=[math.ceil(s*max(1,c)**.5*1.0001) for s in g['sf']]; z2['last'].append(g)
        pen,_=last_step(z2,N,rows)
    out=[]
    for _ in range(SAMPLES):
        q=rnd.sample(range(N),6); e={}; out.append(' '.join(str(e.setdefault(D[q[i]][q[j]],len(e))) for i in range(6) for j in range(i+1,6)))
    fn='seven_eight_sets%d.txt'%n; open(fn,'w').write('\n'.join(out)+'\n'); r=subprocess.run(['./models78','eval',fn],input=numbers(z2,N,pen),capture_output=True,text=True); need(r.returncode==0,r.stdout[-300:])
    W=r.stdout.splitlines(); v=[float(x) for x in W if x[0]!='#']; need(len(v)==SAMPLES,'eval'); mean=sum(v)/SAMPLES; se=(sum((x-mean)**2 for x in v)/SAMPLES**2)**.5
    ev=[x.split() for x in W if x[0]=='#']; ty={int(x[1]):int(x[2]) for x in ev if x[0]=='#type'}; ro=[x for x in ev if x[0]=='#root']; phi=dict(pen); ls=sum(c*float(phi[m]) for m,c in ty.items())/SAMPLES; met_all|={x[1] for x in ro}; types_all|=set(ty)
    need(mean-4*se<=float(bound),name,'mean of V(H)',mean,float(bound)); need(not free or ls>=0,name,'last step')
    print('%s: at most %d on a line and %d on a circle, alpha %.3f; mean of V(H) %.4f +- %.4f <= %.4f; %s%d types; %d rooted facts met'%(name,ml,mc,iso/C,mean,se,float(bound),'sum of the last step %.5f >= 0; '%ls if free else '',len(ty),len(ro)),flush=True)
print('rooted facts met in one of the sets: %d of %d; types met: %d of 114'%(len(met_all),len(z['rooted']),len(types_all)))
ok=len(met_all)>=(900 if n==7 else 600) and len(types_all)>=80; print('CLOSED: all inequalities hold' if ok else 'NOT CLOSED: too few cases'); sys.exit(not ok)
