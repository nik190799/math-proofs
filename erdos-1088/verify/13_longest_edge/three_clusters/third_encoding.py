# third_encoding.py SIZES A1,A2,B1,B2,C1,C2 STEP [omitted rules]: Claim C16, third encoding, by a total preorder of the distances between clusters and classes of the distances inside.
import sys,math,time,itertools as I, numpy as np
from pysat.solvers import Solver
e=lambda x:np.array([math.cos(math.radians(x)),math.sin(math.radians(x))])
S5=[np.zeros(2)]+[e(90*k) for k in range(4)]; P5=[e(72*k) for k in range(5)]; P4=[np.zeros(2)]+[e(72*k) for k in range(4)]
circ=lambda n:(lambda t:[np.zeros(2),e(0),e(t),e(-t)][:n])
rh=lambda t:[e(t)*[1,0],e(t)*[0,1],e(t)*[-1,0],e(t)*[0,-1]]
def forms(n):
    if n==5: return [('S5',lambda t:S5,[0]),('P5',lambda t:P5,[0]),('P4',lambda t:P4,[0])]
    if n==3: return [('iso',circ(3),'c180'),('equi',circ(3),[60])]
    return [('circ',circ(4),'c180'),('c30',circ(4),[30]),('c60',circ(4),[60]),('c120',circ(4),[120]),('c150',circ(4),[150]),('rh',rh,'c45'),('rh30',rh,[30]),('sq',rh,[45]),('pent',lambda t:[e(72*k) for k in range(4)],[0])]
def table(n,axes,step):
    """axes=[(theta,lo,hi)]*2 : direction of axis j in [lo,hi]; yields (name, inner classes, set of class vectors); class 0 fwd,1 up,2 back,3 down, as bitmask"""
    out=[]; prs=list(I.combinations(range(n),2))
    for nm,f,T in forms(n):
        if T=='c180': ts=np.arange(step/2,180,step); ht=step/2
        elif T=='c45': ts=np.arange(step/2,45+step/2,step); ht=step/2
        else: ts=T; ht=0
        # classes at generic parameter
        g=f({'c180':77.7,'c45':17.3}.get(T,T[0]) if isinstance(T,str) else T[0]); D=[math.dist(g[p],g[q]) for p,q in prs]
        cl=[min(j for j in range(len(D)) if abs(D[j]-D[i])<1e-9) for i in range(len(D))]
        vec=set(); hs=step/2
        us=np.arange(hs,360,step)
        for t in ts:
            P=f(t); d0=np.array([math.degrees(math.atan2(*(P[q]-P[p])[::-1])) for p,q in prs])
            rows=[]
            (th0,lo0,hi0),(th1,lo1,hi1)=axes
            def m(d,th,tol):   # d array; bitmask
                r=np.zeros(d.shape,int)
                for b,c in enumerate((0,90,180,270)):
                    w=(90-th) if b%2==0 else th
                    x=np.abs((d-c+180)%360-180); r|=(x<=w+tol+1e-7)<<b
                return r
            a1=np.arange(lo1+step/2,hi1+step/2,step)
            A=m(d0[None,:]+us[:,None]-lo0,th0,ht+hs)      # first axis fixed (lo0==hi0)
            for a in a1:
                B=m(d0[None,:]+us[:,None]-a,th1,ht+hs+hs)
                vec|=set(map(tuple,np.concatenate([A,B],1)))
        V=np.array(sorted(vec,key=lambda v:-sum(bin(x).count('1') for x in v))); keep=[]
        for r in V:
            if not keep or not ((np.array(keep)&r)==r).all(1).any(): keep.append(r)
        out.append((nm,cl,keep))
    return prs,out
def run(sz,rA,rB,rC,step=3.,omit=(),solver='cadical153'):
    th1,th2=7.19,9.4; t0=time.time()
    # frames: axis AB dir 0. cluster A: axes to B (0), to C (alpha). B: axis A->B dir 0, axis B->C dir 180-beta. C: axis A->C as 0, axis B->C dir gamma.
    tabs=[table(sz[0],[(th1,0,0),(th2,*rA)],step),table(sz[1],[(th1,0,0),(th2,180-rB[1],180-rB[0])],step),table(sz[2],[(th2,0,0),(th2,*rC)],step)]
    n=sum(sz); o=[0,sz[0],sz[0]+sz[1]]; K=[range(o[i],o[i]+sz[i]) for i in range(3)]; cl=sum([[i]*sz[i] for i in range(3)],[])
    cnt=[0]; C=[]
    def new(): cnt[0]+=1; return cnt[0]
    pr=list(I.combinations(range(n),2)); key=lambda p,q:(min(p,q),max(p,q))
    X=[p for p in pr if cl[p[0]]!=cl[p[1]]]; J=[p for p in pr if cl[p[0]]==cl[p[1]]]
    le={(x,y):new() for x in X for y in X if x!=y}
    for x,y in I.combinations(X,2): C.append([le[x,y],le[y,x]])
    for x,y,z in I.permutations(X,3): C.append([-le[x,y],-le[y,z],le[x,z]])
    eq={}
    for x,y in I.combinations(X,2):
        v=new(); eq[x,y]=eq[y,x]=v; C+=[[-v,le[x,y]],[-v,le[y,x]],[v,-le[x,y],-le[y,x]]]
    for x,y in I.combinations(J,2): eq[x,y]=eq[y,x]=new()
    for x,y,z in I.combinations(J,3):
        for a,b,c in ((x,y,z),(y,z,x),(z,x,y)): C.append([-eq[a,b],-eq[b,c],eq[a,c]])
    EQ=lambda x,y: True if x==y else eq.get((x,y),False)
    def add(neg,pos):   # AND neg => OR pos
        c=[]
        for l in neg:
            if l is False: return
            if l is not True: c.append(-l)
        for l in pos:
            if l is True: return
            if l is not False: c.append(l)
        C.append(c)
    AX=[((0,1),(0,2)),((0,1),(1,2)),((0,2),(1,2))]; d={}
    for i in range(3):
        for ax in AX[i]:
            for p,q in I.combinations(K[i],2):
                v=[new() for _ in range(4)]; C.append(v); d[ax,p,q]=v; d[ax,q,p]=[v[2],v[3],v[0],v[1]]
                C+= [[-a,-b] for a,b in I.combinations(v,2)]
        prs,T=tabs[i]; tt=[]
        for nm,cls,vec in T:
            t=new(); tt.append(t); sel=[]
            for a,b in I.combinations(range(len(prs)),2):
                x=eq[key(*(K[i][z] for z in prs[a])),key(*(K[i][z] for z in prs[b]))]; C.append([-t,x if cls[a]==cls[b] else -x])
            for r in vec:
                s=new(); sel.append(s)
                for j,m in enumerate(r):
                    p,q=prs[j%len(prs)]; dv=d[AX[i][j//len(prs)],K[i][p],K[i][q]]; C.append([-s]+[dv[b] for b in range(4) if m>>b&1])
            C.append([-t]+sel)
        C.append(tt)
    lt=lambda x,y:-le[y,x]
    for ax in ((0,1),(0,2),(1,2)):
        i,j=ax
        if 'mono' not in omit:
            for p,q in I.permutations(K[i],2):
                for z in K[j]: C.append([-d[ax,p,q][0],lt(key(q,z),key(p,z))])   # q forward => nearer
            for z,w in I.permutations(K[j],2):
                for p in K[i]: C.append([-d[ax,z,w][0],lt(key(p,z),key(p,w))])
        if 'monge' not in omit:
            for p,q in I.permutations(K[i],2):
                for z,w in I.permutations(K[j],2):  # q above p, w above z ; |pw|<=|pz| => |qw|<|qz| ; |qz|<=|pz| => |qw|<|pw|
                    u=[-d[ax,p,q][1],-d[ax,z,w][1]]
                    C.append(u+[-le[key(p,w),key(p,z)],lt(key(q,w),key(q,z))]); C.append(u+[-le[key(q,z),key(p,z)],lt(key(q,w),key(p,w))])
    N=range(n)
    if 'h1' not in omit:
        for z in N:
            R=[p for p in N if p!=z]
            for q in I.combinations(R,5): add([EQ(key(z,q[0]),key(z,w)) for w in q[1:]],[])
            for q in I.combinations([p for p in R if cl[p]!=cl[z]],4): add([EQ(key(z,q[0]),key(z,w)) for w in q[1:]],[])
        for p,q in pr:
            for Z in I.combinations([z for z in N if z not in(p,q)],4): add([EQ(key(z,p),key(z,q)) for z in Z],[])
    for z,w in pr:
        R=[p for p in N if p not in(z,w)]
        if 'circ' not in omit:
            for t in I.combinations(R,3): add([EQ(key(c,t[0]),key(c,t[k])) for c in(z,w) for k in(1,2)],[])
        if 'refl' not in omit:
            for (p,q),(r,s) in I.combinations(list(I.combinations(R,2)),2):
                if len({p,q,r,s})==4:
                    L=[EQ(key(z,p),key(z,q)),EQ(key(w,p),key(w,q)),EQ(key(z,r),key(z,s)),EQ(key(w,r),key(w,s))]
                    add(L,[EQ(key(p,r),key(q,s))]); add(L,[EQ(key(p,s),key(q,r))])
    if 'tame' not in omit:
        for q in I.combinations(N,4): 
            E=[key(*x) for x in I.combinations(q,2)]; add([],[EQ(a,b) for a,b in I.combinations(E,2)]); add([EQ(E[0],b) for b in E[1:]],[])
    s=Solver(solver,bootstrap_with=C); r=s.solve(); print(sz,rA,rB,rC,'step',step,'omit',omit,'clauses',len(C),'SAT' if r else 'UNSAT','%.0fs'%(time.time()-t0),flush=True)
if __name__=='__main__':
    sz=tuple(map(int,sys.argv[1])); r=list(map(float,sys.argv[2].split(','))); om=tuple(sys.argv[4].split(',')) if len(sys.argv)>4 else ()
    run(sz,r[:2],r[2:4],r[4:],float(sys.argv[3]),om)
