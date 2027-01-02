# All sets of 7 integers on a line other than {0,...,6}, and the counts of seven_types.py for the one-parameter types: at most 129 points in S (Lemma 14).
# On a line there are at most 7 points of S, on a circle at most 20.   usage: seven_join.py line7.txt part0.txt part1.txt ...   (parts = outputs of seven_types.py)
TARGET=129      # |S| <= TARGET is to be proved
import itertools as I,math
import os,sys,hashlib; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../five')
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
from off_line import analyse
need(hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest()=='b3a4a4d22ef9cb9f9ac8af82a65a077c0c7f7135437900656cac11552cb3e69d','list')
def together(P,pts):   # bound for the number of isolated places that can be used together; equal within 1e-7 counts as equal (safe side: rounding < 1e-10)
    Q=[2*x for x in P]; X=[(float(h),s*math.sqrt(y)) for h,y in pts for s in(1,-1)]; n=len(X)
    d2=[[(x-q)**2+y*y for q in Q] for x,y in X]; tri=[]
    for t in I.combinations(range(7),3):
        l=[(Q[i]-Q[j])**2 for i,j in I.combinations(t,2)]
        if len(set(l))==3: tri.append((t,l))
    def ok(i,j):
        e=(X[i][0]-X[j][0])**2+(X[i][1]-X[j][1])**2
        for t,l in tri:
            v=sorted(l+[d2[i][k] for k in t]+[d2[j][k] for k in t]+[e])
            if all(v[k+1]-v[k]>1e-7 for k in range(9)): return False
        return True
    adj=[set() for _ in X]
    for i in range(n):
        for j in range(i):
            if ok(i,j): adj[i].add(j); adj[j].add(i)
    # remove a vertex of smallest degree again and again: the member of a clique that is removed first has at that time all others as neighbours
    left=set(range(n)); top=0
    while left:
        v=min(left,key=lambda i:len(adj[i])); top=max(top,len(adj[v])); left.remove(v)
        for u in adj[v]: adj[u].discard(v)
    return top+1 if n else 0
Z={tuple(map(int,l.split()[1:])) for l in open(sys.argv[1]) if l[0]=='Z' and len(l.split())==8}; need(len(Z)==479,'sets of integers')
T=sorted((l for f in sys.argv[2:] for l in open(f) if l[:4]!='DONE'),key=lambda l:(l.split()+['0','0'])[1].zfill(9))
need(hashlib.sha256(''.join(T).encode()).hexdigest()=='a15974c7df2a48b031687c6741dbed7188d0b2552142240417950e3e2ff14093','these are not the lines that seven_types.py writes'); need(len(T)==201,'one-parameter types')
done={}
for l in T: w=l.split(); done[int(w[1])]=int(w[2]); Z|={tuple(map(int,z.split(','))) for z in w[3:]}
open('left7.txt','w').write(' '.join(str(k) for k,n in sorted(done.items()) if 7+n>TARGET)); LEFT=[k for k,n in sorted(done.items()) if 7+n>TARGET]; need(len(LEFT)==20,'types left for irrational.py'); top=max(n for k,n in done.items() if k not in LEFT)
for z in ((0,2,3,4,5,6,8),(0,3,4,5,6,7,10),(0,2,4,5,6,8,10),(0,1,2,4,6,7,8)): need(z in Z,'sets left by lines.py')
print("one-parameter types 201, other points at non-special ratios <=",top,"except for",len(LEFT),"types; integer sets",len(Z),flush=True)
worst=[]
for z in sorted(Z):
    if z==(0,1,2,3,4,5,6): continue
    A=analyse(list(z)); need(A,'no good four'); full,pts=A; c=sum(f[0]=='C' for f in full); L=len(full)-c; m=2*len(pts); q=''
    if 7+7*L+20*c+m>TARGET: q=m; m=together(z,pts)
    worst.append((7+7*L+20*c+m,z,'lines',L,'circles',c,'isolated',q,'->' if q else '',m))
worst.sort(key=lambda t:-t[0]); print("largest bounds for |S|:"); [print("  ",*w) for w in worst[:15]]
need(worst[0][0]<=TARGET and 7+top<=TARGET,'bound'); print('CLOSED: these sets and types, without the irrational ratios of 20 types, leave at most',max(worst[0][0],7+top),'points in all')
