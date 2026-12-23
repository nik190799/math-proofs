# Largest clique of the cell graph on the free circles (all maximal cliques listed).
# Cells that could hold two compatible points are asserted to be the end cells excluded by hand in Lemma 9.
import sys,time,networkx as nx,collections
from circle_cells import *
for b in sys.argv[1]:
    for n in map(int,sys.argv[2:]):
        t=time.time(); N,ok,sc=main(b,n)
        assert all(min(abs(x[4]-p),abs(x[5]-p))<Fr(1,1000) and (b,x[2],x[3],p) in (('3',0,2,2),('3',3,2,1),('4',4,3,1)) for x in sc for p in [2 if (b,x[2])==('3',0) else 1])
        G=nx.from_numpy_array(ok); best=[0,0]; cnt=0
        for q in nx.find_cliques(G):
            c=collections.Counter((N[a][0],N[a][1]) for a in q); w=sum(v if k[0]<0 else min(4,v) for k,v in c.items()); cnt+=1
            if len(q)>best[0]: best[0]=len(q); a0=q
            best[1]=max(best[1],w)
        else: print('   n',n,'ALL cliques',cnt,'max size',best[0],'with cap',best[1],'sec',round(time.time()-t),flush=True)
        for a in a0: x=N[a]; print('      ',(x[2],) if x[0]>=0 else 'F','R' if x[0]>=0 else 's',float(x[3]),'side',x[1],round(float(x[4]),5),round(float(x[5]),5))
