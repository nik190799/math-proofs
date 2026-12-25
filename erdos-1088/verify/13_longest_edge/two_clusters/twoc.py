# twoc.py: the finite step of Lemma 39 (two clusters), first program.   python3 twoc.py K [DROP,...]  |  python3 twoc.py test
# X = S5, P5 or P4 in one disc, K points in the other one; a line that meets both discs makes an angle of at most TH = 17.8 degrees with the line of
# the centres.  Variables: one total preorder on all distances, and "steep" for the pairs of the second cluster.  One SAT problem for each orientation class of X.
# K = 4 must be unsatisfiable in every class (exit 0).  Controls: K = 3 and dropped rules (mono, chain) are satisfiable (exit 1).
# test: the geometric rules on real positions in floating point, with two planted errors.
import sys,itertools as I,cmath,math,random
from pysat.solvers import Solver
D=math.pi/180
SH={'S5':[0]+[cmath.exp(1j*90*i*D) for i in range(4)],'P5':[cmath.exp(1j*72*i*D) for i in range(5)],'P4':[0]+[cmath.exp(1j*72*i*D) for i in range(4)]}
def build(k,W,th,drop=()):
    """W: 5 points, oriented. returns clauses, le var fn"""
    n=5+k; A=range(5); B=range(5,n); ed=list(I.combinations(range(n),2)); ix={}
    for i,(a,b) in enumerate(ed): ix[a,b]=ix[b,a]=i
    m=len(ed); cr={i for i,(a,b) in enumerate(ed) if a<5<=b}; ina={i for i,(a,b) in enumerate(ed) if b<5}; cnt=[0]; le={}
    for i in range(m):
        for j in range(m):
            if i!=j: cnt[0]+=1; le[i,j]=cnt[0]
    C=[]
    for i,j in I.combinations(range(m),2): C.append([le[i,j],le[j,i]])
    for i,j,l in I.permutations(range(m),3): C.append([-le[i,j],-le[j,l],le[i,l]])
    G=[]
    for i in range(m):
        for j in cr:
            if i not in cr: G.append([-le[j,i]])
    ln=lambda i:abs(W[ed[i][0]]-W[ed[i][1]])
    for i,j in I.permutations(ina,2): G.append([le[i,j] if ln(i)<ln(j)+1e-9 else -le[i,j]])
    v={}
    for a,b in I.combinations(B,2): cnt[0]+=1; v[a,b]=cnt[0]
    # X: vertical pairs (up order) and horizontal pairs (right order)
    VA=[];HA=[]
    for a,b in I.combinations(A,2):
        t=cmath.phase(W[b]-W[a])
        if t<=th-math.pi/2 or t>th+math.pi/2+1e-12: a,b=b,a; t=cmath.phase(W[b]-W[a])
        (VA if abs(t-math.pi/2)<=th else HA).append((a,b))
    T=[]
    for q in I.combinations(range(n),4):
        e=[ix[p] for p in I.combinations(q,2)]; c=[]
        if all(p<5 for p in q): continue
        for i,j in I.combinations(e,2):
            key=('e',min(i,j),max(i,j))
            if key not in v: cnt[0]+=1; v[key]=cnt[0]; C+= [[-cnt[0],le[i,j]],[-cnt[0],le[j,i]]]
            c.append(v[key])
        T.append(c)
    if 'mono' not in drop:
        for a,b in HA:
            for z in B: G.append([-le[ix[a,z],ix[b,z]]])      # b is to the right: nearer
        for z,w in I.combinations(B,2):                         # z<w: not v -> w to the right -> farther from A
            for a in A: G.append([v[z,w],-le[ix[a,w],ix[a,z]]])
    if 'monge' not in drop:
        for a,b in VA:
            for z,w in I.combinations(B,2): G.append([-v[z,w],-le[ix[a,w],ix[a,z]],-le[ix[b,z],ix[b,w]]])
    if 'chain' not in drop:
        for x,y,z in I.combinations(B,3): G+=[[-v[x,y],-v[y,z],-le[ix[x,z],ix[x,y]]],[-v[x,y],-v[y,z],-le[ix[x,z],ix[y,z]]]]
    if 'tr' not in drop:
        for x,y,z in I.combinations(B,3): G+=[[-v[x,y],-v[y,z],v[x,z]],[v[x,y],v[y,z],-v[x,z]]]
    if '33c' not in drop:
        for z in B:
            for t in I.combinations(A,3):
                i,j,l=[ix[p,z] for p in t]; G.append([-le[i,j],-le[j,l],-le[l,i]])
    def e(p,q,r,t):
        i,j=ix[p,q],ix[r,t]
        if i==j: return None
        key=('e',min(i,j),max(i,j))
        if key not in v: cnt[0]+=1; v[key]=cnt[0]; C.append([-cnt[0],le[i,j]]); C.append([-cnt[0],le[j,i]]); C.append([cnt[0],-le[i,j],-le[j,i]])
        return v[key]
    if T and not getattr(build,'plain',0):
        R=[]; P=range(n)
        for q in list(v):
            if q[0]=='e': C.append([v[q],-le[q[1],q[2]],-le[q[2],q[1]]])
        if 'bis' not in drop:
            for p,q in I.combinations(P,2):
                for z in I.combinations([z for z in P if z not in(p,q)],4): R.append([-e(y,p,y,q) for y in z])
        if 'cent' not in drop:
            for z,w in I.combinations(P,2):
                for t in I.combinations([p for p in P if p not in(z,w)],3): R.append([-e(x,t[0],x,t[i]) for x in(z,w) for i in(1,2)])
        if 'refl' not in drop:
            for z,w in I.combinations(P,2):
                for (p,q),(u,y) in I.combinations(list(I.combinations([p for p in P if p not in(z,w)],2)),2):
                    if {p,q}&{u,y}: continue
                    h=[-e(z,p,z,q),-e(w,p,w,q),-e(z,u,z,y),-e(w,u,w,y)]; R+=[h+[e(p,u,q,y)],h+[e(p,y,q,u)]]
        if 'eq4' not in drop:
            for q in I.combinations(P,4):
                ds=list(I.combinations(q,2)); R.append([-e(*ds[0],*x) for x in ds[1:]])
        if 'circ' not in drop:
            for z in P:
                for q in I.combinations([p for p in P if p!=z],5): R.append([-e(z,q[0],z,r) for r in q[1:]])
        T+=R
    return C,G,T,le,v,ix,ed,cnt[0]
def orients(ty,th):
    Z=SH[ty]; cr=set()
    for a,b in I.combinations(range(5),2):
        t=cmath.phase(Z[b]-Z[a])/D
        for s in(90,-90):
            for u in(th/D,-th/D): cr.add(round((s+u-t)%360,8))
    cr=sorted(cr); gaps=[(y-x)%360 for x,y in zip(cr,cr[1:]+cr[:1])]; return [x+g/2 for x,g in zip(cr,gaps)],min(gaps)
if __name__=='__main__':
    th=17.8*D; L,R1,R2=15/32,.0625,.08        # the discs for the test: angle 17.70 degrees
    print('theta %.2f degrees'%(th/D))
    if sys.argv[1]=='test':
        # rules G on real positions (floats); plants: swapped clusters / wrong theta
        random.seed(3); bad=[0,0,0]; N=0
        for it in range(400):
            ty=random.choice(list(SH)); r=random.uniform(.02,R1); ph=random.uniform(0,2*math.pi) if it%2 else random.choice(orients(ty,th)[0])*D
            W=[cmath.exp(1j*ph)*z for z in SH[ty]]; P=[r*z for z in W]; B=[]
            while len(B)<4:
                if random.random()<.8:   # on a bisector of X, or of X and a circle
                    a,b=random.sample(P,2); nn=(b-a)*1j/abs(b-a); m=(a+b)/2; t=((L-m)*nn.conjugate()).real+random.uniform(-R2,R2); z=m+t*nn
                else: z=L+R2*random.random()*cmath.exp(6.283j*random.random())
                if abs(z-L)<=R2 and all(abs(z-w)>1e-4 for w in B): B.append(z)
                elif random.random()<.2: B.append(L+R2*random.random()*cmath.exp(6.283j*random.random()))
            for pl in range(3):
                Bs=B if pl!=1 else [z-2*L for z in B]      # plant 1: cluster on the wrong side
                key=lambda z:(z*cmath.exp(-1j*th)).real; Q=sorted(Bs,key=key); P_=P+Q
                C,G,T,le,v,ix,ed,nv=build(4,W,th if pl!=2 else .02)  # plant 2: cone too small
                d=[abs(P_[a]-P_[b]) for a,b in ed]; val={}
                for (i,j),x in le.items(): val[x]=d[i]<=d[j]+1e-10
                for kk,x in v.items():
                    if kk[0]!='e':
                        t=cmath.phase(P_[kk[1]]-P_[kk[0]]); val[x]=abs(abs(t)-math.pi/2)<=(th if pl!=2 else .02)
                if any(not any(val[abs(l)]==(l>0) for l in c) for c in G): bad[pl]+=1
            N+=1
        print('real pairs of clusters',N,'violating the rules (true, wrong side, small cone):',bad); ok=bad[0]==0 and bad[1]>0 and bad[2]>0; print('RESULT','ok' if ok else 'FAILED'); sys.exit(0 if ok else 1)
    k=int(sys.argv[1]); drop=sys.argv[2].split(',') if len(sys.argv)>2 else []
    tot=0
    for ty in SH:
        O,g=orients(ty,th); r=[0,0]
        for ph in O:
            W=[cmath.exp(1j*ph*D)*z for z in SH[ty]]; C,G,T,le,v,ix,ed,nv=build(k,W,th,drop)
            with Solver(name='glucose4',bootstrap_with=C+G+T) as S: r[S.solve()]+=1
        print(ty,'k',k,'drop',drop,'orientations',len(O),'smallest gap %.2f deg'%g,'UNSAT',r[0],'SAT',r[1],flush=True); tot+=r[1]
    print('Lemma 39: unsatisfiable in every orientation class' if tot==0 else 'satisfiable in %d orientation classes'%tot); sys.exit(0 if tot==0 else 1)
