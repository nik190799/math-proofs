# The two admissible shapes on chart edges: (sym) arc 150 deg, t = 1/5 (points at 0, 60, 90, 150 deg) and (out) arc 150 deg, t = 2/5 (0, 60, 120, 150 deg).
# All candidate points (common points of two circles, and of a bisector and a circle) and all squared distances lie in Q(zeta_24) adjoined at
# most two square roots.  Computed with 1000 digits; two numbers count as equal if they differ by less than 1e-400, and the program reports
# AMBIGUOUS if some difference lies between 1e-400 and 1e-40 (two different compared numbers differ by far more than 1e-200, see the text).
# Prints, for each shape, the number of candidate points besides O, the four points and the axis, and the largest clique of compatible ones.
# usage: exact_shapes.py   (exit 0 iff no comparison is ambiguous and the cliques are at most 14 (sym) and 16 (out))
import sys, mpmath as mp, itertools as it, networkx as nx
mp.mp.dps=1000; EPS=mp.mpf(10)**-400
def ab2(z): return z.real**2+z.imag**2
near=set(); worst={}
def eq(a,b):
    d=abs(a-b)
    if d<EPS: return True
    if d<mp.mpf(10)**-40: near.add('AMBIGUOUS')
    return False
for name,deg,tr in [('sym 150 1/5',(0,60,90,150),list(it.combinations(range(4),3))),('out 150 2/5',(0,60,120,150),[(0,1,3),(0,2,3),(1,2,3)])]:
    p=[mp.expjpi(mp.mpf(a)/180) for a in deg]; D={(i,j):ab2(p[i]-p[j]) for i in range(4) for j in range(4)}
    C=[]
    for t in tr:
        for k in t:
            for a,b in it.combinations(t,2):
                if not any(k==c and eq(D[a,b],r) for c,r in C): C.append((k,D[a,b]))
    pts=[]
    for (k,r),(l,s) in it.combinations(C,2):
        if k==l: continue
        d=p[l]-p[k]; e=D[k,l]; a=(e+r-s)/2; h2=e*r-a*a
        if h2<-EPS: continue
        h=mp.sqrt(h2) if h2>EPS else mp.mpf(0); pts+=[p[k]+d/e*mp.mpc(a,h),p[k]+d/e*mp.mpc(a,-h)]
    for i,j in it.combinations(range(4),2):
        u=mp.expjpi(mp.mpf(deg[i]+deg[j])/360)
        for k,r in C:
            q=p[k]*mp.conj(u); h2=r-q.imag**2
            if h2<-EPS: continue
            h=mp.sqrt(h2) if h2>EPS else mp.mpf(0); pts+=[u*(q.real+h),u*(q.real-h)]
    Z=[]
    for z in pts:
        if eq(ab2(z),0) or eq(ab2(z),1): continue
        d=[ab2(z-x) for x in p]
        if name[0]=='s' and eq(d[0],d[3]): continue
        if not all(any(eq(d[a],d[b]) for a,b in it.combinations(t,2)) or any(eq(d[k],D[a,b]) for k in t for a,b in it.combinations(t,2)) for t in tr): continue
        if any(ab2(z-w)<EPS**2 for w in Z): continue
        Z.append(z)
    X=[mp.mpc(0)]+p; G=nx.Graph(); G.add_nodes_from(range(len(Z))); dx=[[ab2(z-x) for x in X] for z in Z]
    for a,b in it.combinations(range(len(Z)),2):
        zz=ab2(Z[a]-Z[b])
        if all(any(eq(x,y) for x,y in it.combinations((zz,dx[a][i],dx[a][j],dx[b][i],dx[b][j],ab2(X[i]-X[j])),2)) for i,j in it.combinations(range(5),2)): G.add_edge(a,b)
    w=max(map(len,nx.find_cliques(G))) if len(Z) else 0; worst[name]=w
    print(name,'circles',len(C),'points',len(Z),'edges',G.number_of_edges(),'largest clique',w,near or 'no ambiguous comparison',flush=True)
ok=not near and worst['sym 150 1/5']<=14 and worst['out 150 2/5']<=16
print('RESULT',('largest cliques %d (sym) and %d (out)'%(worst['sym 150 1/5'],worst['out 150 2/5'])) if ok else 'FAILED'); sys.exit(0 if ok else 1)
