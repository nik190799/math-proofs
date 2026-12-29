# All types of 7 points on a line other than {0,...,6} and {0,+-a,+-b,+-c} at a generic ratio: at most 182 points in S (Lemma 14; at most 7 points on a line, 20 on a circle).
# usage: seven_join.py out7.txt part0.txt part1.txt ...   (parts = outputs of seven_types.py)
import itertools as I,math
import os,sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../five')
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
from off_line import analyse
import hashlib; need(hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest()=='b3a4a4d22ef9cb9f9ac8af82a65a077c0c7f7135437900656cac11552cb3e69d','list')
def clique(P,full,pts):   # number of isolated places that can be used together; equal within 1e-7 counts as equal (safe side: rounding < 1e-10)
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
    deg=[0]*n
    for i in range(n):
        for j in range(i):
            if ok(i,j): deg[i]+=1;deg[j]+=1
    return max(deg)+1
Z={tuple(map(int,l.split()[1:])) for l in open(sys.argv[1]) if l[0]=='Z' and len(l.split())==8}; G=[l for l in open(sys.argv[1]) if l[0]=='G' and l.count('(')==7]
need(len(Z)==479 and sum(l.startswith('G mode1') for l in G)==201 and len(G)==203,'list of types'); done={}; ndone=0
for f in sys.argv[2:]:
    for l in open(f):
        w=l.split()
        if w[0]=='T': done[int(w[1])]=int(w[2]); Z|={tuple(map(int,z.split(','))) for z in w[3:]}
        ndone+=w[0]=='DONE'
need(set(done)==set(range(201)) and ndone==len(sys.argv)-2,'one-parameter types missing'); top=max(done.values())
Z|={(0,2,3,4,5,6,8),(0,3,4,5,6,7,10),(0,2,4,5,6,8,10)}   # from lines.py
print("one-parameter types 201, other points at non-special parameter <=",top,"; integer sets",len(Z),flush=True)
worst=[]
for z in sorted(Z):
    if z==(0,1,2,3,4,5,6): continue
    A=analyse(list(z)); need(A,'no good four'); full,pts=A; c=sum(f[0]=='C' for f in full); L=len(full)-c; m=2*len(pts); q=''
    if 7+7*L+20*c+m>182: q=m; m=clique(z,full,pts)
    worst.append((7+7*L+20*c+m,z,'lines',L,'circles',c,'isolated',q,'->' if q else '',m))
worst.sort(key=lambda t:-t[0]); print("largest bounds for |S|:"); [print("  ",*w) for w in worst[:15]]
need(worst[0][0]<=182 and 7+top<=182,'bound'); print('CLOSED: these types leave at most',max(worst[0][0],7+top),'points in all')
