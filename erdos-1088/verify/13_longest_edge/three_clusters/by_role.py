# by_role.py SIZES rng=A1,A2,B1,B2,C1,C2 [notame nomono nomonge swapU solver=NAME falsify]: Claim C16, e.g. 443 rng=46,72,46,72,48,80 (ranges of the angles alpha, beta, gamma in degrees).
# Points of a cluster are labelled by their role in the isosceles form (no permutation symmetry is left; all equalities inside a cluster are constants of the form).
# The direction of a pair is c + k*t + u (exact, integers in 1/200 degree); cells in (t, u, angle of the axis) are boxes of integers, so the tables contain no floating point.
# falsify: random real clusters, how many violate a clause (0 wanted; swapU is a planted error).
import sys,itertools as I,time,random,math
import numpy as np
from pysat.solvers import Solver
Un=200
TH1,TH2=int(7.19*Un),int(9.4*Un)
RA,RC=((44,68),(58,88)) if 'wide' in sys.argv else ((47,62),(60,83)); RB=RA
for z in sys.argv:                       # rng=A1,A2,B1,B2,C1,C2: ranges of the three angles in degrees
    if z[:4]=='rng=': r_=list(map(int,z[4:].split(','))); RA,RB,RC=r_[:2],r_[2:4],r_[4:]
G=lambda s:[[tuple(map(int,p)) for p in c.split()] for c in s.split('|')]
arms={(0,1):(0,0),(0,2):(0,2),(0,3):(0,-2),(1,2):(90,1),(1,3):(-90,-1),(2,3):(-90,0)}   # k in units of 1/2
rh={(0,1):(180,-2),(0,2):(180,0),(0,3):(180,2),(1,2):(180,2),(1,3):(-90,0),(2,3):(0,-2)}
pe={(p,q):(90+36*(p+q),0) for p,q in I.combinations(range(4),2)}
F4=[('circ',0,180,arms,G('01 02 03|12 13|23')),('circ30',30,30,arms,G('01 02 03 23|12 13')),('circ60',60,60,arms,G('01 02 03 12 13|23')),('circ120',120,120,arms,G('01 02 03|12 13 23')),
    ('circ150',150,150,arms,G('01 02 03 23|12 13')),('rh',0,45,rh,G('01 12 23 03|02|13')),('rh30',30,30,rh,G('01 12 23 03 13|02')),('sq',45,45,rh,G('01 12 23 03|02 13')),('pent',0,0,pe,G('01 12 23|02 13 03'))]
i3={(0,1):(0,0),(0,2):(0,2),(1,2):(90,1)}
F3=[('iso',0,180,i3,G('01 02|12')),('equi',60,60,i3,G('01 02 12'))]
# 5 points (Lemma 31): S5 square+centre, P5 pentagon, P4 four vertices + centre; the point 0 is the centre in S5, P4
s5={(0,1):(0,0),(0,2):(90,0),(0,3):(180,0),(0,4):(270,0),(1,2):(135,0),(2,3):(225,0),(3,4):(315,0),(1,4):(225,0),(1,3):(180,0),(2,4):(270,0)}
p5={(p,q):(90+36*(p+q),0) for p,q in I.combinations(range(5),2)}
p4={**{(0,j):(72*(j-1),0) for j in range(1,5)},**{(p+1,q+1):(90+36*(p+q),0) for p,q in I.combinations(range(4),2)}}
F5=[('S5',0,0,s5,G('01 02 03 04|12 23 34 14|13 24')),('P5',0,0,p5,G('01 12 23 34 04|02 13 24 03 14')),('P4',0,0,p4,G('01 02 03 04|12 23 34|13 24 14'))]
F2=[('two',0,0,{(0,1):(0,0)},G('01'))]
FORMS={2:F2,3:F3,4:F4,5:F5}
def masks(lo,hi,th):
    """bitmask of classes 1=Fwd 2=Up 4=Back 8=Down possible for relative directions in [lo,hi] (integers), closed"""
    m=np.zeros(lo.shape,np.int64); full=360*Un
    for b,(c,w) in enumerate(((0,90*Un-th),(90*Un,th),(180*Un,90*Un-th),(270*Un,th))):
        # [lo,hi] meets [c-w,c+w]+360k  <=> exists k
        k=np.ceil((lo-(c+w))/full-1e-12).astype(np.int64)   # smallest k with c+w+360k>=lo ; corrected below in integers
        for kk in (k-1,k,k+1): m|=np.where((c+w+kk*full>=lo)&(c-w+kk*full<=hi),1<<b,0)
    return m
def table(form,ax,su=2,sg=1.5,st=2):
    """ax=(th1,th2,base,sgn,(lo,hi)): second axis has direction base+sgn*g, g in range; first axis direction 0"""
    nm,t0,t1,D,_=form; th1,th2,rng=ax; prs=list(D)
    T=np.arange(t0*Un,t1*Un,st*Un) if t1>t0 else np.array([t0*Un]); dT=st*Un if t1>t0 else 0
    U=np.arange(0,360*Un,int(su*Un/2)); dU=int(su*Un/2)
    A=np.arange(int(rng[0]*Un),int(rng[1]*Un),int(sg*Un)); dA=int(sg*Un)
    t,u,a=[z.ravel() for z in np.meshgrid(T,U,A,indexing='ij')]; cols=[]
    for f in (0,1):
        for p in prs:
            c,k=D[p]; lo=c*Un+u+np.minimum(k*t,k*(t+dT))//2-1; hi=c*Un+u+dU+np.maximum(k*t,k*(t+dT))//2+1
            if f: lo=lo-(a+dA); hi=hi-a
            cols.append(masks(lo,hi,(th1,th2)[f]))
    M=np.unique(np.stack(cols,1),axis=0)
    # drop dominated vectors
    M=M[np.argsort(-np.array([sum(bin(x).count('1') for x in r) for r in M]))]; keep=[]
    for r in M:
        if not keep or not ((np.array(keep)&r)==r).all(1).any(): keep.append(r)
    return prs,[tuple(map(int,r)) for r in keep]
def build(sz,opt=()):
    n=sum(sz); off=[0,sz[0],sz[0]+sz[1]]; K=[list(range(off[i],off[i]+sz[i])) for i in range(3)]; cl=[i for i in range(3) for _ in K[i]]
    N=[0]; C=[]
    def new(): N[0]+=1; return N[0]
    P=list(I.combinations(range(n),2)); X=[p for p in P if cl[p[0]]!=cl[p[1]]]; J=[p for p in P if cl[p[0]]==cl[p[1]]]
    o=lambda p,q:(p,q) if p<q else (q,p)
    lt={(x,y):new() for x in X for y in X if x!=y}; eq={}
    for x,y in I.combinations(X,2):
        e=new(); eq[x,y]=eq[y,x]=e; C.append([lt[x,y],lt[y,x],e]); C+= [[-lt[x,y],-lt[y,x]],[-e,-lt[x,y]],[-e,-lt[y,x]]]
    for x,y,z in I.permutations(X,3):
        C.append([-lt[x,y],lt[x,z],lt[z,y]])           # negative transitivity: x<y => x<z or z<y (this alone makes 'neither' an equivalence relation)
        if x<y: C.append([-eq[x,z],-eq[z,y],eq[x,y]])
    for x,y in I.combinations(J,2): eq[x,y]=eq[y,x]=new()     # value fixed by the form
    if 'nointrans' not in opt:
        for x,y,z in I.combinations(J,3):
            a_,b_,c_=eq[x,y],eq[y,z],eq[x,z]; C+=[[-a_,-b_,c_],[-a_,-c_,b_],[-b_,-c_,a_]]
    def E(a,b,c,d):
        x,y=o(a,b),o(c,d); 
        return 'T' if x==y else eq.get((x,y))
    def clause(neg,pos=()):
        c=[]
        for l in neg:
            if l is None: return
            if l!='T': c.append(-l)
        for l in pos:
            if l=='T': return
            if l is not None: c.append(l)
        C.append(c)
    # directions
    AX=[(0,1),(0,2),(1,2)]; axof={0:(0,1),1:(0,2),2:(1,2)}; d={}
    for i in range(3):
        for f in axof[i]:
            for p,q in I.combinations(K[i],2):
                v=[new() for _ in range(4)]; C.append(v); C+=[[-x,-y] for x,y in I.combinations(v,2)]; d[f,p,q]=v; d[f,q,p]=v[2:]+v[:2]
    # frames: cluster A: first axis AB dir 0, second AC dir +alpha. B: AB dir 0, BC dir 180-beta. C: AC as 0, BC dir = 180-beta-alpha = gamma.
    ax=[(TH1,TH2,RA),(TH1,TH2,(180-RB[1],180-RB[0])),(TH2,TH2,RC)]; if_turn=40 if 'turn' in opt else 0
    types=[]; info=[]
    for i in range(3):
        ty=[]
        for form in FORMS[sz[i]]:
            a=ax[i]; prs,tb=table(form,(a[0],a[1],(a[2][0]+if_turn,a[2][1]+if_turn))); T=new(); ty.append(T); g={p:j for j,G_ in enumerate(form[4]) for p in G_}; sel=[]
            for p,q in I.combinations(prs,2):
                x=eq[tuple(K[i][z] for z in p),tuple(K[i][z] for z in q)]; C.append([-T,x if g[p]==g[q] else -x])
            for v in tb:
                s=new(); sel.append(s)
                for j,m in enumerate(v):
                    if m!=15: p=prs[j%len(prs)]; C.append([-s]+[d[axof[i][j//len(prs)],K[i][p[0]],K[i][p[1]]][b] for b in range(4) if m>>b&1])
            C.append([-T]+sel); info.append((i,form[0],len(tb),sel))
        C.append(ty); C+=[[-x,-y] for x,y in I.combinations(ty,2)]; types.append(ty)
    ngeo0=len(C)
    U,Dn=(1,3)
    for f,(i,j) in enumerate(AX):
        if 'nomono' not in opt:
            for p,q in I.permutations(K[i],2):      # q-p points towards K[j]: q nearer
                for z in K[j]: C.append([-d[f,p,q][0],lt[o(q,z),o(p,z)]])
            for p,q in I.permutations(K[j],2):
                for z in K[i]: C.append([-d[f,p,q][0],lt[o(p,z),o(q,z)]])
        if 'nomonge' not in opt:
            for p,q in I.permutations(K[i],2):
                for z,w in I.permutations(K[j],2):   # q above p, w above z:  not(|pw|>|pz|) => |qw|<|qz| ; and the mirrored statement (roles of clusters exchanged)
                    s=3 if 'swapU' in opt else 1
                    C.append([-d[f,p,q][1],-d[f,z,w][s],lt[o(p,z),o(p,w)],lt[o(q,w),o(q,z)]])
                    C.append([-d[f,p,q][1],-d[f,z,w][s],lt[o(p,z),o(q,z)],lt[o(q,w),o(p,w)]])
    if 'M' in opt:
        A=[new() for _ in K[0]]; B_=[new() for _ in K[1]]; C.append(A); C.append(B_)
        for i,u in enumerate(K[0]):
            for j,v in enumerate(K[1]):
                for m in K[2]: C.append([-A[i],-B_[j],E(m,u,m,v)])
    # option cyc: D-edges i-k, j-k, i-g, j-h between the clusters 0 = {i,h,..}, 1 = {j,g,..}, 2 = {k,..}; no distance exceeds them, no other D-edge at i, j (degree 2) nor i-j
    if 'cyc' in opt:
        W=[(i,h,j,g,k) for i,h in I.permutations(K[0],2) for j,g in I.permutations(K[1],2) for k in K[2]]; sel=[]
        for i,h,j,g,k in W:
            z=new(); sel.append(z); top=(i,k)
            for x in ((j,k),(i,g),(h,j)): C.append([-z,E(*top,*x)])
            for x in X:
                if x!=o(*top): C.append([-z,-lt[o(*top),x]])
            for q in range(n):
                if cl[q]!=0 and q not in (k,g): C.append([-z,-E(i,q,*top)])
                if cl[q]!=1 and q not in (k,h): C.append([-z,-E(j,q,*top)])
        C.append(sel)
    # (H1), circles, bisectors, reflection
    for z in range(n):
        R=[p for p in range(n) if p!=z]
        for q in I.combinations(R,5): clause([E(z,q[0],z,w) for w in q[1:]])
        for q in I.combinations([p for p in R if cl[p]!=cl[z]],4): clause([E(z,q[0],z,w) for w in q[1:]])
    for p,q in P:
        for Z in I.combinations([z for z in range(n) if z not in (p,q)],4): clause([E(z,p,z,q) for z in Z])
    for z,w in P:
        R=[p for p in range(n) if p not in (z,w)]
        for t in I.combinations(R,3): clause([E(c,t[0],c,t[k]) for c in (z,w) for k in (1,2)])
        for (p,q),(r,s) in I.combinations(list(I.combinations(R,2)),2):
            if len({p,q,r,s})==4:
                L=[E(c,*x) for c,x in ()] ; L=[E(z,p,z,q),E(w,p,w,q),E(z,r,z,s),E(w,r,w,s)]
                clause(L,[E(p,r,q,s)]); clause(L,[E(p,s,q,r)])
    for q in I.combinations(range(n),4):
        e=[o(*x) for x in I.combinations(q,2)]; clause([E(*e[0],*x) for x in e[1:]])
    ngeo=len(C)
    if 'notame' not in opt:
        for q in I.combinations(range(n),4):
            clause([],[E(*x,*y) for x,y in I.combinations([o(*z) for z in I.combinations(q,2)],2)])
    return N[0],C,ngeo,types,info,dict(lt=lt,eq=eq,d=d,K=K,cl=cl,X=X,J=J,axof=axof)
def real(rng,sz):
    """random real triple of clusters, not tame; returns points and angles"""
    e=lambda x:np.array([math.cos(math.radians(x)),math.sin(math.radians(x))])
    while True:
        al,be=rng.uniform(47,62),rng.uniform(47,62)
        if 60<=180-al-be<=83: break
    ga=180-al-be; c=[np.zeros(2),e(0),e(al)*math.sin(math.radians(be))/math.sin(math.radians(ga))]; pts=[];fm=[]
    for i,k in enumerate(sz):
        fi=rng.randrange(len(FORMS[k])); nm,t0,t1,D,_=FORMS[k][fi]; t=rng.uniform(t0+.5,t1-.5) if t1>t0 else t0; fm.append(fi)
        if nm[:4] in('circ','iso','equi'): Q=[np.zeros(2),e(0),e(t),e(-t)][:k]
        elif nm=='two': Q=[np.zeros(2),e(0)]
        elif nm=='S5': Q=[np.zeros(2)]+[e(90*j) for j in range(4)]
        elif nm=='P5': Q=[e(72*j) for j in range(5)]
        elif nm=='P4': Q=[np.zeros(2)]+[e(72*j) for j in range(4)]
        elif nm=='pent': Q=[e(72*j) for j in range(4)]
        else: Q=[e(t)*[1,0],e(t)*[0,1],e(t)*[-1,0],e(t)*[0,-1]]
        m=sum(Q)/k; Q=[q-m for q in Q]; r=max(math.hypot(*q) for q in Q); u=rng.uniform(0,360); R=np.array([e(u),e(u+90)]).T
        s=rng.uniform(.005,.0434)/r; sh=e(rng.uniform(0,360))*rng.uniform(0,.0435-s*r) if s*r<.0435 else 0
        pts+=[c[i]+sh+s*(R@q) for q in Q]
    return pts,c,fm
def falsify(sz,opt,N=60):
    rng=random.Random(4); nv,C,ng,types,info,V=build(sz,opt); bad=0
    for _ in range(N):
        p,c,fm=real(rng,sz); T=set(); L={x:math.dist(p[x[0]],p[x[1]]) for x in V['X']+V['J']}
        for (x,y),v in V['lt'].items():
            if L[x]<L[y]-1e-10: T.add(v)
        for (x,y),v in V['eq'].items():
            if abs(L[x]-L[y])<=1e-10: T.add(v)
        for i,ty in enumerate(types): T.add(ty[fm[i]])
        ds=[c[1]-c[0],c[2]-c[0],c[2]-c[1]]; th=(7.19,9.4,9.4)
        for (f,a,b),v in V['d'].items():
            if a>b: continue
            w=p[b]-p[a]; r=(math.degrees(math.atan2(w[1],w[0])-math.atan2(ds[f][1],ds[f][0])))%360
            k=[j for j in range(4) if min(abs(r-90*j),360-abs(r-90*j))<=((90-th[f]) if j%2==0 else th[f])][0]; T.add(v[k])
        S=[cl for cl in C[:ng]]; sels=set(s for x in info for s in x[3]); viol=0
        # selectors: choose those consistent
        byneg={}
        for cl in S:
            if -cl[0] in sels: byneg.setdefault(-cl[0],[]).append(cl[1:])
        for s in sels:
            if all(any(l in T for l in cl) for cl in byneg.get(s,())): T.add(s)
        for cl in S:
            if not any((l in T) if l>0 else (-l not in T) for l in cl): viol+=1
        bad+=viol>0
    return bad,N
if __name__=='__main__':
    sz=tuple(map(int,sys.argv[1])); opt=sys.argv[2:]; name=next((x[7:] for x in opt if x[:7]=='solver='),'cadical153'); t0=time.time()
    if 'falsify' in opt: print('falsifier',sz,opt,'violating samples %d of %d'%falsify(sz,opt),'%.0fs'%(time.time()-t0)); sys.exit()
    nv,C,ng,types,info,V=build(sz,opt); print('vars',nv,'clauses',len(C),'tables',[(x[1],x[2]) for x in info],'%.0fs'%(time.time()-t0),flush=True)
    S=Solver(name,bootstrap_with=C); n1=len(types[0]); sat=0; k=0
    cubes=[(i,j) for i in range(len(types[0])) for j in range(len(types[1])) if not (sz[0]==sz[1] and i>j)]
    for i,j in cubes:
        t1=time.time(); r=S.solve(assumptions=[types[0][i],types[1][j]]); k+=1
        print(' cube',FORMS[sz[0]][i][0],FORMS[sz[1]][j][0],'SAT' if r else 'UNSAT','%.1f'%(time.time()-t1),flush=True); sat+=bool(r)
        if r: break
    print('RESULT',sz,opt,name,'SAT' if sat else 'UNSAT, all %d cubes'%k,'%.0fs'%(time.time()-t0),flush=True)
