# with_four.py SIZES [notame nomono nomonge nosemi]: Claim C16, second encoding, written from the statement, for clusters of 3 and 4 points; used by with_five.py.
import sys, itertools, math, time
import numpy as np
from pysat.solvers import Solver
TH={'AB':7.19,'AC':9.4,'BC':9.4}
def shapes():
    out=[]  # (name, param centers, halfstep, func)
    h=1.0
    def t1(f):
        f=math.radians(f); return np.array([[0,0]]+[[math.cos(k*f),math.sin(k*f)] for k in (-1,0,1)])
    def rh(e):
        e=math.radians(e); return np.array([[math.cos(e),0],[0,math.sin(e)],[-math.cos(e),0],[0,-math.sin(e)]])
    def pe(_):
        return np.array([[math.cos(math.radians(72*k)),math.sin(math.radians(72*k))] for k in (0,1,2,3)])
    return [('t1',np.arange(1,180,2*h),h,t1),('rh',np.arange(1,45.01,2*h),h,rh),('pe',np.array([0.]),0,pe)]
def shapes3():
    h=1.0
    def iso(f):   # apex 0
        f=math.radians(f); return np.array([[0,0],[1,0],[math.cos(f),math.sin(f)]])
    return [('iso',np.arange(1,181,2*h),h,iso)]
def dirclass(lo,hi,th):
    """possible classes of directions in [lo,hi] degrees relative to axis: F forward,B back,U up,D down (closed, superset)"""
    res=set(); eps=1e-6
    def meets(a,b):
        for s in range(-3,4):
            if lo<=b+360*s+eps and hi>=a+360*s-eps: return True
        return False
    if meets(-(90-th),90-th): res.add('F')
    if meets(90+th,270-th): res.add('B')
    if meets(90-th,90+th): res.add('U')
    if meets(-90-th,-90+th): res.add('D')
    return frozenset(res)
def configs(n,axes,rot_step=2.0,ang_step=2.5):
    """axes: list for given third-angle range; first axis direction 0, second axis at sign*ang; ang in [lo,hi]
       returns set of (possible classes ax1 per pair, ax2 per pair, eq table)"""
    (th1,th2,sgn,lo,hi)=axes
    prs=list(itertools.combinations(range(n),2)); out=set()
    angs=np.arange(lo+ang_step/2,hi+ang_step/2,ang_step)
    for name,ps,h,f in (shapes() if n==4 else shapes3()):
        for p in ps:
            sub=[f(q) for q in np.linspace(p-h,p+h,9)] if h else [f(p)]
            # direction range & length range over the parameter cell (endpoints; smooth monotone, add margin)
            dirs=[];lens=[]
            for (i,j) in prs:
                ds=[];ls=[]
                for P in sub:
                    v=P[j]-P[i]; l=math.hypot(*v); ls.append(l)
                    if l>1e-9: ds.append(math.degrees(math.atan2(v[1],v[0])))
                base=ds[len(ds)//2]; dd=[(d-base+180)%360-180 for d in ds]
                m=0.02 if h else 1e-7
                dirs.append((base+min(dd)-m,base+max(dd)+m)); lens.append((min(ls)-1e-3*bool(h)-1e-9,max(ls)+1e-3*bool(h)+1e-9))
            # forced equalities by shape
            forced=set()
            if name=='t1': forced|={((0,1),(0,2)),((0,2),(0,3)),((1,2),(2,3))}
            if name=='rh': forced|={((0,1),(1,2)),((1,2),(2,3)),((2,3),(0,3))}
            if name=='pe': forced|={((0,1),(1,2)),((1,2),(2,3)),((0,2),(1,3)),((0,2),(0,3))}
            if name=='iso': forced|={((0,1),(0,2))}
            eq=[]
            for a,b in itertools.combinations(range(len(prs)),2):
                if (prs[a],prs[b]) in forced: eq.append(1)
                elif max(lens[a][0],lens[b][0])>min(lens[a][1],lens[b][1]): eq.append(0)
                else: eq.append(2)
            eq=tuple(eq)
            for r in np.arange(rot_step/2,360,rot_step):
                c1=tuple(dirclass(d[0]+r-rot_step/2,d[1]+r+rot_step/2,th1) for d in dirs)
                if n==3 or True:
                    for g in angs:
                        c2=tuple(dirclass(d[0]+r-rot_step/2-sgn*g-ang_step/2,d[1]+r+rot_step/2-sgn*g+ang_step/2,th2) for d in dirs)
                        out.add((c1,c2,eq))
    return prs,out
def prune(cs):
    cs=list(cs); 
    def le(x,y): return all(a<=b for a,b in zip(x[0],y[0])) and all(a<=b for a,b in zip(x[1],y[1])) and all(a==b or b==2 for a,b in zip(x[2],y[2]))
    cs.sort(key=lambda c:-sum(map(len,c[0]))-sum(map(len,c[1])))
    keep=[]
    for c in cs:
        if not any(le(c,k) for k in keep): keep.append(c)
    return keep
def build(sizes,mono=True,monge=True,tame=True,semi=True,cfgs=None):
    n=sum(sizes); cl=[];
    for k,s in enumerate(sizes): cl+= [k]*s
    off=[0,sizes[0],sizes[0]+sizes[1]]
    cnt=[0]; C=[]
    def new(): cnt[0]+=1; return cnt[0]
    P=list(itertools.combinations(range(n),2)); ix={}
    for t,(i,j) in enumerate(P): ix[i,j]=ix[j,i]=t
    inter=[cl[i]!=cl[j] for i,j in P]; m=len(P)
    E={};L={}
    T=new(); C.append([T])
    for a in range(m):
        E[a,a]=T
        for b in range(a+1,m):
            if inter[a]!=inter[b]: E[a,b]=E[b,a]=-T
            else: E[a,b]=E[b,a]=new()
    I=[a for a in range(m) if inter[a]]
    for a,b in itertools.combinations(I,2):
        L[a,b]=new();L[b,a]=new(); C+= [[L[a,b],L[b,a],E[a,b]],[-L[a,b],-L[b,a]],[-L[a,b],-E[a,b]],[-L[b,a],-E[a,b]]]
    for grp in (I,[a for a in range(m) if not inter[a]]):
        for a,b,c in itertools.combinations(grp,3):
            x,y,z=E[a,b],E[b,c],E[a,c]; C+=[[-x,-y,z],[-x,-z,y],[-y,-z,x]]
    for a,b,c in itertools.permutations(I,3):
        C.append([-L[a,b],-L[b,c],L[a,c]]); C.append([-E[a,b],-L[b,c],L[a,c]]); C.append([-L[a,b],-E[b,c],L[a,c]])
    e=lambda p,q,r,s:E[ix[p,q],ix[r,s]]
    for Q in itertools.combinations(range(n),4):
        pr=[ix[x] for x in itertools.combinations(Q,2)]
        lits=[E[a,b] for a,b in itertools.combinations(pr,2)]
        if tame: C.append(lits)
        C.append([-E[pr[0],b] for b in pr[1:]])
    # H1
    for x in range(n):
        o=[p for p in range(n) if p!=x]
        for Q in itertools.combinations(o,5): C.append([-e(x,Q[0],x,q) for q in Q[1:]])
        if semi:
            o=[p for p in o if cl[p]!=cl[x]]
            for Q in itertools.combinations(o,4): C.append([-e(x,Q[0],x,q) for q in Q[1:]])
    for p,q in P:
        o=[z for z in range(n) if z not in(p,q)]
        for Q in itertools.combinations(o,4): C.append([-e(z,p,z,q) for z in Q])
    # two centres of a triple
    for p,q,r in itertools.combinations(range(n),3):
        o=[z for z in range(n) if z not in(p,q,r)]
        for z,w in itertools.combinations(o,2): C.append([-e(z,p,z,q),-e(z,q,z,r),-e(w,p,w,q),-e(w,q,w,r)])
    # F5
    for z,w in itertools.combinations(range(n),2):
        o=[(p,q) for p,q in P if len({p,q,z,w})==4]
        for (p,q),(u,v) in itertools.combinations(o,2):
            if len({p,q,u,v})<4: continue
            b=[-e(z,p,z,q),-e(w,p,w,q),-e(z,u,z,v),-e(w,u,w,v)]
            C.append(b+[e(p,u,q,v)]); C.append(b+[e(p,v,q,u)])
    # directions: D[k][axis] [i,j] -> class vars
    names='ABC'; axes=[('AB','AC'),('AB','BC'),('AC','BC')]
    D={}
    for k in range(3):
        pts=range(off[k],off[k]+sizes[k])
        for ax in axes[k]:
            for i,j in itertools.combinations(pts,2):
                v={c:new() for c in 'FBUD'}; C.append(list(v.values()))
                for c,d in itertools.combinations('FBUD',2): C.append([-v[c],-v[d]])
                D[ax,i,j]=v; D[ax,j,i]={'F':v['B'],'B':v['F'],'U':v['D'],'D':v['U']}
        prs,cf=cfgs[k]; sel=[]
        loc=[(off[k]+i,off[k]+j) for i,j in prs]
        for c1,c2,eq in cf:
            s=new(); sel.append(s)
            for ax,cc in ((axes[k][0],c1),(axes[k][1],c2)):
                for (i,j),al in zip(loc,cc):
                    if len(al)<4: C.append([-s]+[D[ax,i,j][c] for c in al])
            for (a,b),t in zip(itertools.combinations(range(len(prs)),2),eq):
                x=E[ix[loc[a]],ix[loc[b]]]
                if t==1:C.append([-s,x])
                if t==0:C.append([-s,-x])
        C.append(sel)
    pt=[list(range(off[k],off[k]+sizes[k])) for k in range(3)]
    for ax in ('AB','AC','BC'):
        k,l=names.index(ax[0]),names.index(ax[1])
        if mono:
            for i,j in itertools.permutations(pt[k],2):   # j-i forward => j nearer to z in l
                for z in pt[l]: C.append([-D[ax,i,j]['F'],L[ix[z,j],ix[z,i]]])
            for i,j in itertools.permutations(pt[l],2):   # j-i forward => j farther from cluster k
                for z in pt[k]: C.append([-D[ax,i,j]['F'],L[ix[z,i],ix[z,j]]])
        if monge:
            for p,q in itertools.permutations(pt[k],2):
                for z,w in itertools.permutations(pt[l],2):
                    # q-p up, w-z up, |pz|>=|pw| -> |qz|>|qw|
                    C.append([-D[ax,p,q]['U'],-D[ax,z,w]['U'],L[ix[p,z],ix[p,w]],L[ix[q,w],ix[q,z]]])
    return cnt[0],C,(ix,E,L,D,off,pt)
def allcfg(sizes):
    # cluster A: axis AB dir 0, AC at +alpha ; B: axis AB dir 0, BC axis (B->C) at 180-beta ; C: axis AC dir 0, BC at +gamma (dir 180-beta - alpha = gamma)
    r=[]
    for k,ax in enumerate([(TH['AB'],TH['AC'],1,47,62),(TH['AB'],TH['BC'],1,118,133),(TH['AC'],TH['BC'],1,60,83.5)]):
        prs,o=configs(sizes[k],ax); o2=prune(o); print('cluster',k,len(o),len(o2),flush=True); r.append((prs,o2))
    return r
if __name__=='__main__':
    sizes=tuple(map(int,sys.argv[1])); opt=set(sys.argv[2:])
    t=time.time(); cf=allcfg(sizes); print('cfg',time.time()-t,flush=True)
    nv,C,_=build(sizes,mono='nomono' not in opt,monge='nomonge' not in opt,tame='notame' not in opt,semi='nosemi' not in opt,cfgs=cf)
    print(nv,len(C),time.time()-t,flush=True)
    s=Solver('cadical153',bootstrap_with=C); r=s.solve(); print(sizes,opt,'SAT' if r else 'UNSAT',round(time.time()-t,1))
