# compatibility graph on S\P from the five pickles; clique bound. High precision clustering.
import pickle,itertools,collections,sys
import networkx as nx
from mpmath import mp,mpf,mpc,cos,sin,pi,exp
mp.dps=110
D={c:pickle.load(open('sols_%s.pkl'%c,'rb')) for c in('off','mix','same','adj','far')}
for c in D:
    print(c,len(D[c][0]),'solutions; families:',[x[:2] for x in D[c][1]])
    assert all(x[1] is not None for x in D[c][1])   # every family: z' is an image of z under D5
c1,s1=cos(2*pi/5),sin(2*pi/5);w=[exp(2j*pi*k/5) for k in range(5)]
xy=lambda a,b:mpc(a,(b-a*c1)/s1)
orb=lambda u:[u*r for r in w]+[u.conjugate()*r for r in w]
reps=[];grid=collections.defaultdict(list);maxd=mpf(0)
def vid(u):
    global maxd
    k=(int(mp.floor(u.real*1000)),int(mp.floor(u.imag*1000)))
    for i in range(-1,2):
        for j in range(-1,2):
            for n in grid[k[0]+i,k[1]+j]:
                if abs(reps[n]-u)<mpf(10)**-60:maxd=max(maxd,abs(reps[n]-u));return n
    reps.append(u);grid[k].append(len(reps)-1);return len(reps)-1
G=nx.Graph();minw=mpf(9);org=collections.defaultdict(set)
for c in D:
    for v in D[c][0]:
        v=[mpf(x) for x in v];z,y=xy(*v[:2]),xy(*v[3:5]);minw=min(minw,abs(z-y))
        assert abs(abs(z-y)**2-v[6])<mpf(10)**-80
        for a,b in zip(orb(z),orb(y)):
            a,b=vid(a),vid(b);assert a!=b;G.add_edge(a,b);org[c].add((min(a,b),max(a,b)))
iso=G.copy()
nv=len(reps);orbs=set()
for n in list(G):
    o=sorted(set(vid(x) for x in orb(reps[n])));orbs.add(tuple(o))
    for a,b in itertools.combinations(o,2):G.add_edge(a,b)
print('listed points',nv,'with orbits',len(reps),'orbits by size',collections.Counter(map(len,orbs)),'edges per case',{c:len(x) for c,x in org.items()})
P=sorted(reps,key=lambda u:u.real);m=min(abs(P[i]-P[j]) for i in range(len(P)) for j in range(i+1,min(i+40,len(P))))
print('cluster width',mp.nstr(maxd,3),' least |zz\'|',mp.nstr(minw,5),' least gap between vertices (nearby in x)',mp.nstr(m,5))
cq=lambda H:max(nx.find_cliques(H),key=len)
print('max isolated degree',max(d for _,d in iso.degree()),'clique isolated edges',len(cq(iso)))
b=cq(G);print('MAX CLIQUE with all same-orbit pairs joined:',len(b),' => |S| <= 6 +',max(len(b),10))
# refined: same-orbit pair joined only if really compatible (floats 1e-60)
K=w;Dk=lambda z:[abs(z-k)**2 for k in K]
def comp(z,y):
    d,e,W=Dk(z),Dk(y),abs(z-y)**2
    def rep(L):
        L=sorted(L);return any(L[i+1]-L[i]<mpf(10)**-50 for i in range(len(L)-1))
    return all(rep([W,d[i],d[j],e[i],e[j],abs(K[i]-K[j])**2]) for i,j in itertools.combinations(range(5),2)) and all(rep([W,abs(z)**2,abs(y)**2,mpf(1),d[i],e[i]]) for i in range(5))
H=nx.Graph();H.add_nodes_from(G);bad=0
for a,b_ in G.edges():
    if comp(reps[a],reps[b_]):H.add_edge(a,b_)
    elif iso.has_edge(a,b_):bad+=1
print('float-refined graph: listed pairs failing the direct test',bad,'max clique',len(cq(H)))
print('---- all types (also points on the unit circle), same-orbit edges only as the families allow')
U=['uoff-uoff','ua0-ua1','ua0-ua2','ua0-uoff','ua0-a0','ua0-a1','ua0-a2','uoff-off','uoff-a0','ua0-off']
D.update({c:pickle.load(open('sols_%s.pkl'%c,'rb')) for c in U});print({c:(len(D[c][0]),[x[:2] for x in D[c][1]]) for c in D})
assert all(not D[c][1] for c in U)
from fractions import Fraction as Fr
def fl(x):return mpf(Fr(x[0]).numerator)/Fr(x[0]).denominator+mp.sqrt(5)*Fr(x[1]).numerator/Fr(x[1]).denominator
phi=(1+mp.sqrt(5))/2
for d,m,f in D['off'][1]:
    if m[0]==1:   # rotation by k: |zz'| = 2 rho sin(36 k): constant on the flat, gives rho
        r=[v for p,v in f if p==6][0];assert all(x==('0','0') for x in r[:6]) and r[6]==('1','0')
        rho=mp.sqrt(-fl(r[7]))/(2*sin(pi*min(m[1],5-m[1])/5));print('rotation family',m,'rho =',mp.nstr(rho,20));assert abs(rho-(phi if m[1] in(1,4) else 1/phi))<1e-90
G=nx.Graph()
for c in D:
    for v in D[c][0]:
        v=[mpf(x) for x in v];z,y=xy(*v[:2]),xy(*v[3:5]);assert abs(z-y)>0.01;minw=min(minw,abs(z-y))
        for a,b in zip(orb(z),orb(y)):
            a,b=vid(a),vid(b);assert a!=b;G.add_edge(a,b)
iso=G.copy();tiny=mpf(10)**-60
for n in list(G):
    z=reps[n];o=[vid(x) for x in orb(z)];ax=len(set(o))==5;r=abs(z)
    if abs(r-1)<tiny:continue
    for i in range(1,10):
        ok= ax or i>=5 or (i in(1,4) and abs(r-phi)<tiny) or (i in(2,3) and abs(r-1/phi)<tiny)
        if ok and o[i]!=n:G.add_edge(n,o[i])
print('vertices',len(G),'cluster width',mp.nstr(maxd,3),'least |zz\'|',mp.nstr(minw,5))
P=sorted(reps,key=lambda u:u.real);m=9
for i in range(len(P)):
    j=i+1
    while j<len(P) and P[j].real-P[i].real<m:m=min(m,abs(P[i]-P[j]));j+=1
print('least gap between vertices',mp.nstr(m,5))
b=cq(G);print('MAX CLIQUE',len(b),'=> |S| <=',6+max(5,len(b)));print('sizes of maximal cliques',collections.Counter(len(c) for c in nx.find_cliques(G)))
seen=set()
for c in nx.find_cliques(G):
    if len(c)>=4:
        t=tuple(sorted(mp.nstr(abs(reps[i]),6) for i in c))
        if t not in seen:seen.add(t);print(len(c),'radii',t)
pickle.dump([(complex(reps[a]),complex(reps[b_])) for a,b_ in iso.edges()],open('isoedges.pkl','wb'))
