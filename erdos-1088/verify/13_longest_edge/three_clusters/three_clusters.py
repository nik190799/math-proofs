# three_clusters.py nX nXp nC SOLVER STEP [drop,...]: Claim C16. Clusters X (with a) and X' (with b) of radius 1/16, C of diameter at most .08, in the frames of the claim.
# Lists of possible positions on an interval grid of STEP degrees; an entry is the set of possible direction classes of each pair. drop: leave out rules
# (mono, monge, refl, tame, share, T0, T1, T2) as a control.
import sys,itertools as I,time,math,cmath,random
import numpy as np
TAB,TC=7.19,9.4                                   # half-cones (deg): asin(1/8)=7.181; asin((1/16+.08/sqrt3)/.6688)=9.36
DL={'A':(44.,65.4),'B':(114.6,136.),'C':(59.9,97.)} # axis1 - axis0 ; frames A:(ab),(aC)  B:(ab),(bC)  C:(aC),(bC)
TH={'A':(TAB,TC),'B':(TAB,TC),'C':(TC,TC)}
def shapes(n):
    """(tlo,thi,{(p,q):(c,k)},classes of equal pairs)"""
    out=[]
    K={(0,1):(0,0),(0,2):(0,1),(0,3):(0,-1),(1,2):(90,.5),(1,3):(-90,-.5),(2,3):(-90,0)}
    kc=[{(0,1),(0,2),(0,3)},{(1,2),(1,3)},{(2,3)}]
    if n==4:
        for l,h in ((0,30),(30,60),(60,120),(120,150),(150,180)): out.append((l,h,K,kc))
        out+= [(30,30,K,[kc[0]|kc[2],kc[1]]),(150,150,K,[kc[0]|kc[2],kc[1]]),(60,60,K,[kc[0]|kc[1],kc[2]]),(120,120,K,[kc[0],kc[1]|kc[2]])]
        Rr={(0,1):(180,0),(0,2):(180,-1),(0,3):(180,1),(1,2):(0,1),(1,3):(0,-1),(2,3):(-90,0)}
        s={(0,2),(0,3),(1,2),(1,3)}
        out+= [(0,30,Rr,[s,{(0,1)},{(2,3)}]),(30,45,Rr,[s,{(0,1)},{(2,3)}]),(30,30,Rr,[s|{(2,3)},{(0,1)}]),(45,45,Rr,[s,{(0,1),(2,3)}])]
        out.append((0,0,{(p,q):(90+36*(p+q),0) for p,q in I.combinations(range(4),2)},[{(0,1),(1,2),(2,3)},{(0,2),(1,3),(0,3)}]))
    if n==3:
        F={(0,1):(0,0),(0,2):(0,1),(1,2):(90,.5)}; g=[{(0,1),(0,2)},{(1,2)}]
        out+= [(0,60,F,g),(60,180,F,g),(60,60,F,[g[0]|g[1]])]
    return out
def masks(d,h,th):
    """possible states of directions d+-h (deg) in a frame of half-cone th: bits R1 U2 L4 D8"""
    m=np.zeros(d.shape,np.int64)
    for bit,c,w in ((1,0,90-th),(2,90,th),(4,180,90-th),(8,270,th)):
        x=np.abs((d-c+180)%360-180); m|=np.where(x<=w+h+1e-6,bit,0)
    return m
SW=lambda m:((m&3)<<2)|((m&12)>>2)
def table(typ,n,step,sortfrom):
    prs=list(I.combinations(range(n),2)); res={}
    dl,dh=DL[typ]; nd=max(1,math.ceil((dh-dl)/step)); D=dl+(np.arange(nd)+.5)*(dh-dl)/nd; hd=(dh-dl)/nd/2
    nu=math.ceil(360/step); U=(np.arange(nu)+.5)*360/nu; hu=180/nu
    for l,h,F,cls in shapes(n):
        nt=max(1,math.ceil((h-l)/step)); ht=(h-l)/nt/2; eqm=tuple(frozenset(map(frozenset,c)) for c in cls)
        for i in range(nt):
            t=l+(2*i+1)*ht; uu,dd=[x.ravel() for x in np.meshgrid(U,D,indexing='ij')]; cols=[]
            for f in (0,1):
                for p in prs:
                    c,k=F[p]; cols.append(masks(c+k*t+uu-(dd if f else 0),abs(k)*ht+hu+(hd if f else 0),TH[typ][f]))
            res.setdefault((eqm),set()).update(map(tuple,np.unique(np.array(cols).T,axis=0)))
    # labels
    out=set(); L=len(prs)
    for eqm,S in res.items():
        for pm in I.permutations(range(n)):       # point i -> label pm[i]
            inv=[0]*n
            for i,x in enumerate(pm): inv[x]=i
            idx=[];
            for p,q in prs:
                x,y=inv[p],inv[q]; idx.append((prs.index((min(x,y),max(x,y))),x>y))
            cl=frozenset(frozenset(frozenset(pm[x] for x in e) for e in c) for c in eqm)
            for s in S:
                r=[]
                for f in (0,L):
                    for (j,sw),(p,q) in zip(idx,prs):
                        m=int(s[f+j]); m=SW(m) if sw else m
                        if f==0 and p>=sortfrom: m&=3       # labels >= sortfrom sorted by the order "R or U" in frame 0
                        r.append(m)
                    if 0 in r: break
                if 0 not in r: out.add((cl,tuple(r)))
    # drop dominated entries
    G={}
    for c,r in out: G.setdefault(c,[]).append(r)
    fin=[]
    for c,R in G.items():
        A=np.array(R); A=A[np.argsort([-sum(bin(x).count('1') for x in r) for r in R],kind='stable')]; keep=np.zeros((0,A.shape[1]),np.int64); buf=[]
        for r in A:
            if len(keep) and np.any(np.all((r&~keep)==0,axis=1)): continue
            keep=np.vstack([keep,r])
        fin+=[(c,tuple(map(int,r))) for r in keep]
    return fin
def build(ns,step,drop=()):
    N=sum(ns); K=[]; o=0
    for n in ns: K.append(list(range(o,o+n))); o+=n
    cid=[c for c in range(3) for _ in K[c]]; a,b=K[0][0],K[1][0]; cl=[]; nv=[0]
    def new(): nv[0]+=1; return nv[0]
    ed=list(I.combinations(range(N),2)); fs=lambda p,q:(p,q) if p<q else (q,p)
    EQ={}
    for d,e in I.combinations(ed,2): EQ[d,e]=EQ[e,d]=new()
    for x,y,z in I.combinations(ed,3):
        A,B,C=EQ[x,y],EQ[y,z],EQ[x,z]; cl+=[[-A,-B,C],[-A,-C,B],[-B,-C,A]]
    cr=[e for e in ed if cid[e[0]]!=cid[e[1]]]; ins=[e for e in ed if cid[e[0]]==cid[e[1]]]
    for d in cr:
        for e in ins: cl.append([-EQ[d,e]])
    LT={(d,e):new() for d in cr for e in cr if d!=e}
    for d,e in I.combinations(cr,2):
        x,y,z=LT[d,e],LT[e,d],EQ[d,e]; cl+=[[x,y,z],[-x,-y],[-x,-z],[-y,-z]]
    for d,e,f in I.permutations(cr,3): cl.append([-LT[d,e],-LT[e,f],LT[d,f]]); cl.append([-LT[d,e],-EQ[fs(*e),f] if 0 else -EQ[e,f],LT[d,f]])
    lt=lambda p,q,r,s:LT[fs(p,q),fs(r,s)]; eq=lambda p,q,r,s:EQ[fs(p,q),fs(r,s)]
    for e in cr:
        if e!=fs(a,b): cl.append([-LT[fs(a,b),e]])
    # frames
    FR=((0,1),(0,2),(1,2)); ST={}
    for f in FR:
        for c in f:
            for p,q in I.combinations(K[c],2):
                v=[new() for _ in range(4)]; cl.append(v); cl+=[[-x,-y] for x,y in I.combinations(v,2)]
                ST[f,p,q]=v; ST[f,q,p]=[v[2],v[3],v[0],v[1]]
        L,R=K[f[0]],K[f[1]]
        if 'mono' not in drop:
            for p,q in I.permutations(L,2):
                for z in R: cl.append([-ST[f,p,q][0],lt(z,q,z,p)])
            for p,q in I.permutations(R,2):
                for z in L: cl.append([-ST[f,p,q][0],lt(z,p,z,q)])
        if 'monge' not in drop:                   # p below q, z below w: |pz|>=|pw| => |qz|>|qw| ; same with roles exchanged
            for p,q in I.permutations(L,2):
                for z,w in I.permutations(R,2):
                    cl.append([-ST[f,p,q][1],-ST[f,z,w][1],lt(p,z,p,w),lt(q,w,q,z)])
                    cl.append([-ST[f,p,q][1],-ST[f,z,w][1],lt(z,p,z,q),lt(w,q,w,p)])
    info={}
    for c,(typ,fr) in enumerate((('A',(FR[0],FR[1])),('B',(FR[0],FR[2])),('C',(FR[1],FR[2])))):
        if 'T%d'%c in drop: continue
        n=ns[c]; T=table(typ,n,step,0 if typ=='C' else 1); info[c]=T; k=K[c]; prs=list(I.combinations(range(n),2)); ys=[]; sup={}
        lits=[ST[f,k[p],k[q]] for f in fr for p,q in prs]; e2=list(I.combinations(prs,2))
        for cls,r in T:
            y=new(); ys.append(y)
            for v,m in zip(lits,r):
                for j in range(4):
                    if m>>j&1: sup.setdefault(v[j],[]).append(y)
                    else: cl.append([-y,-v[j]])
            for d,e in e2:
                x=EQ[(k[d[0]],k[d[1]]),(k[e[0]],k[e[1]])]; s=any(frozenset(d) in g and frozenset(e) in g for g in cls)
                cl.append([-y,x if s else -x]); sup.setdefault(x if s else -x,[]).append(y)
        cl.append(ys)
        for v in lits:
            for j in range(4): cl.append([-v[j]]+sup.get(v[j],[]))
        for d,e in e2:
            x=EQ[(k[d[0]],k[d[1]]),(k[e[0]],k[e[1]])]
            for l in (x,-x): cl.append([-l]+sup.get(l,[]))
    V=range(N)
    for Q in I.combinations(V,4) if 'tame' not in drop else (): cl.append([EQ[x,y] for x,y in I.combinations(list(I.combinations(Q,2)),2)])
    for z in V:
        for Q in I.combinations([p for p in V if p!=z],5): cl.append([-eq(z,Q[0],z,r) for r in Q[1:]])
    for p,q in I.combinations(V,2):
        for Z in I.combinations([z for z in V if z not in(p,q)],4): cl.append([-eq(z,p,z,q) for z in Z])
    for z,w in I.combinations(V,2):
        for t in I.combinations([p for p in V if p not in(z,w)],3): cl.append([-eq(x,t[0],x,t[i]) for x in(z,w) for i in(1,2)])
        if 'refl' not in drop:
            for (p,q),(u,v) in I.combinations(list(I.combinations([p for p in V if p not in(z,w)],2)),2):
                if len({p,q,u,v})==4:
                    h=[-eq(z,p,z,q),-eq(w,p,w,q),-eq(z,u,z,v),-eq(w,u,w,v)]; cl+=[h+[eq(p,u,q,v)],h+[eq(p,v,q,u)]]
    for p in V:
        if p not in(a,b): cl+=[[-eq(p,a,p,b)],[-eq(p,b,a,b)]] if cid[p]==0 else [[-eq(p,a,p,b)],[-eq(p,a,a,b)]] if cid[p]==1 else [[-eq(p,a,p,b)],[-eq(p,a,a,b)],[-eq(p,b,a,b)]]
    if 'share' not in drop:
        for c,d in I.combinations(K[2],2): cl.append([eq(c,x,d,y) for x in(a,b) for y in(a,b)])
    return cl,ST,EQ,LT,K,info,nv[0]
if __name__=='__main__':
    from pysat.solvers import Solver
    ns=list(map(int,sys.argv[1:4])); name=sys.argv[4]; step=float(sys.argv[5]); drop=sys.argv[6].split(',') if len(sys.argv)>6 else []
    t=time.time(); cl,*_,info,n=build(ns,step,drop); print(ns,'step',step,'tables',[len(info[c]) for c in info],'clauses',len(cl),'%.0fs'%(time.time()-t),flush=True)
    t=time.time()
    with Solver(name=name,bootstrap_with=cl) as S: r=S.solve()
    print(ns,name,step,drop,'SAT' if r else 'UNSAT','%.0fs'%(time.time()-t),flush=True)
