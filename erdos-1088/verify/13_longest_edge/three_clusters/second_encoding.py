# second_encoding.py [CONTROLS]: Claim C16, second encoding, written from the text only; shares no code with three_clusters.py and uses no grid.
# The direction of every pair of points of an isosceles set of 3 or 4 points is c + k t + u, with a parameter t of the form and the angle u of its position; the direction in the frame of
# the second axis is less by the angle d between the two axes. So the possible vectors of direction classes (flat, steep, each forwards or backwards) are the cells cut out by linear
# inequalities in (t, u, d); they are enumerated completely, each decided by a linear programme (HiGHS), with the inequalities relaxed by 1e-7 degrees.
# The rules are the clauses named in the text; at most 4 points on a circle about a point. No argument: the three triples of sizes, each must be UNSAT (exit status 0).
# With the argument "test": random isosceles sets, placed by coordinates; their direction classes and equal distances must be in the lists; with one axis turned by 40 degrees
# many are not (planted error).
# With the argument "controls": one rule left out, (Mono), (Monge) or the condition on four points; each must be SAT (exit status 0).
import sys,itertools as I,time,math,random
from scipy.optimize import linprog
from pysat.solvers import Solver
T1,T2=7.19,9.4                                         # largest angle of a line through two discs with the axis: pair (a,b), pairs (a,M), (b,M)
# forms with labelled points: name, range of t, direction (c,k) of q-p for each pair (p,q), classes of equal distances
def shapes(n):
    if n==3:
        D={(0,1):(0,0),(0,2):(0,1),(1,2):(90,.5)}; g=[[(0,1),(0,2)],[(1,2)]]
        return [('iso',0,180,D,g),('equi',60,60,D,[[(0,1),(0,2),(1,2)]])]
    r=[]
    D={(0,1):(0,0),(0,2):(0,1),(0,3):(0,-1),(1,2):(90,.5),(1,3):(-90,-.5),(2,3):(-90,0)}
    s=[(0,1),(0,2),(0,3)];h=[(1,2),(1,3)];c=[(2,3)]
    r+=[('circ',0,180,D,[s,h,c])]+[('circ%d'%t,t,t,D,g) for t,g in ((30,[s+c,h]),(150,[s+c,h]),(60,[s+h,c]),(120,[s,h+c]))]
    D={(0,1):(180,0),(0,2):(180,-1),(0,3):(180,1),(1,2):(0,1),(1,3):(0,-1),(2,3):(-90,0)}; s=[(0,2),(0,3),(1,2),(1,3)]
    r+=[('rh',0,45,D,[s,[(0,1)],[(2,3)]]),('rh30',30,30,D,[s+[(2,3)],[(0,1)]]),('sq',45,45,D,[s,[(0,1),(2,3)]])]
    r+=[('pent',0,0,{(p,q):(90+36*(p+q),0) for p,q in I.combinations(range(4),2)},[[(0,1),(1,2),(2,3)],[(0,2),(1,3),(0,3)]])]
    return r
def feas(A,b,bd):
    r=linprog([0,0,0],A_ub=A,b_ub=b,bounds=bd,method='highs'); return r.status==0
def cells(n,sh,th,dr):
    nm,tl,th_,D,g=sh; prs=list(I.combinations(range(n),2)); forms=[(D[p][0],D[p][1],0,th[0]) for p in prs]+[(D[p][0],D[p][1],1,th[1]) for p in prs]
    order=[j+f*len(prs) for j in range(len(prs)) for f in (0,1)]; bd=[(tl,th_),(0,360),dr]; out=set(); eps=1e-7
    def rec(i,A,b,st):
        if i==len(order): out.add(tuple(st[j] for j in range(len(order)))); return
        c,k,e,t0=forms[order[i]]; row=[k,1,-e]
        lo=c+min(k*tl,k*th_)-(dr[1] if e else 0); hi=c+max(k*tl,k*th_)+360-(dr[0] if e else 0)
        for s,(m,w) in enumerate(((0,90-t0),(90,t0),(180,90-t0),(270,t0))):
            for z in range(-4,5):
                a_,b_=m+360*z-w-eps,m+360*z+w+eps
                if a_>hi or b_<lo: continue
                A2=A+[row,[-x for x in row]]; b2=b+[b_-c,-(a_-c)]
                if feas(A2,b2,bd): st[order[i]]=s; rec(i+1,A2,b2,st)
    rec(0,[],[],{}); return out
TAB={}
FR={'X':((T1,T2),(44.,65.4)),'Y':((T1,T2),(114.6,136.)),'C':((T2,T2),(59.9,97.))}
def table(typ,n):
    if (typ,n) in TAB: return TAB[typ,n]
    th,dr=FR[typ]; r=[]; prs=list(I.combinations(range(n),2))
    for sh in shapes(n):
        t=time.time(); c=cells(n,sh,th,dr); print('cluster',{'X':'a','Y':'b','C':'C'}[typ],'points',n,'form',sh[0],'vectors',len(c),'%.0f s'%(time.time()-t),flush=True)
        for role in (range(n) if typ!='C' else (0,)):
            pm=[role]+[x for x in range(n) if x!=role]  # label i has role pm[i]
            cl=[frozenset(tuple(sorted((pm.index(p),pm.index(q)))) for p,q in g) for g in sh[4]]
            for s in c:
                v=[]
                for f in (0,1):
                    for (i,j) in prs:
                        p,q=pm[i],pm[j]; x=s[prs.index((min(p,q),max(p,q)))+f*len(prs)]; v.append(x if p<q else (x+2)%4)
                r.append((tuple(v),cl))
    TAB[typ,n]=r; return r
def solve(ns,drop=(),cap=4,name='cadical153'):
    n=sum(ns); K=[list(range(ns[0])),list(range(ns[0],ns[0]+ns[1])),list(range(ns[0]+ns[1],n))]; cid=[c for c in range(3) for _ in K[c]]; a,b=0,ns[0]
    E=list(I.combinations(range(n),2)); ix={}
    for k,(i,j) in enumerate(E): ix[i,j]=ix[j,i]=k
    m=len(E); cr=[k for k,(i,j) in enumerate(E) if cid[i]!=cid[j]]; cnt=[0]; C=[]
    def new(): cnt[0]+=1; return cnt[0]
    # eq only within clusters-pairs and within cross-pairs; order LE on cross
    eq={}; le={}; inn=[k for k in range(m) if k not in set(cr)]
    for L in (cr,inn):
        for x,y in I.combinations(L,2): eq[x,y]=eq[y,x]=new()
    for x in cr:
        for y in cr:
            if x!=y: le[x,y]=new()
    for x,y in I.combinations(cr,2): C+=[[le[x,y],le[y,x]],[-eq[x,y],le[x,y]],[-eq[x,y],le[y,x]],[eq[x,y],-le[x,y],-le[y,x]]]
    for x,y,z in I.permutations(cr,3): C.append([-le[x,y],-le[y,z],le[x,z]])
    for x,y,z in I.combinations(inn,3): 
        p,q,r=eq[x,y],eq[y,z],eq[x,z]; C+=[[-p,-q,r],[-p,-r,q],[-q,-r,p]]
    e=lambda p,q,r,s:eq.get((ix[p,q],ix[r,s]))
    def neg(L,co=()):
        if any(x is None for x in L): return
        C.append([-x for x in L]+[x for x in co if x])
    lt=lambda p,q,r,s:-le[ix[r,s],ix[p,q]]
    st={}
    for f,(c1,c2) in enumerate(((0,1),(0,2),(1,2))):
        for c in (c1,c2):
            for p,q in I.combinations(K[c],2):
                v=[new() for _ in range(4)]; C.append(v); C.extend([-x,-y] for x,y in I.combinations(v,2))
                st[f,p,q]=v; st[f,q,p]=v[2:]+v[:2]
        for p,q in I.permutations(K[c1],2):
            if 'mono' not in drop:
                for z in K[c2]: C.append([-st[f,p,q][0],lt(z,q,z,p)])
        for p,q in I.permutations(K[c2],2):
            if 'mono' not in drop:
                for z in K[c1]: C.append([-st[f,p,q][0],lt(z,p,z,q)])
        if 'monge' not in drop:
          for p,q in I.permutations(K[c1],2):
            for z,w in I.permutations(K[c2],2):
                C.append([-st[f,p,q][1],-st[f,z,w][1],lt(p,z,p,w),lt(q,w,q,z)]); C.append([-st[f,p,q][1],-st[f,z,w][1],lt(z,p,z,q),lt(w,q,w,p)])
    for c,(ty,fr) in enumerate((('X',(0,1)),('Y',(0,2)),('C',(1,2)))):
        if 'T'+ty in drop: continue
        T=table(ty,ns[c]); prs=list(I.combinations(range(ns[c]),2)); sel=[]
        for v,cl in T:
            y=new(); sel.append(y); g={p:i for i,G in enumerate(cl) for p in G}
            for j,s in enumerate(v): p,q=prs[j%len(prs)]; C.append([-y,st[fr[j//len(prs)],K[c][p],K[c][q]][s]])
            for d,h in I.combinations(prs,2):
                x=e(K[c][d[0]],K[c][d[1]],K[c][h[0]],K[c][h[1]]); C.append([-y,x if g[d]==g[h] else -x])
        C.append(sel)
    V=range(n)
    if 'tame' not in drop:
        for q in I.combinations(V,4): C.append([x for x in (eq.get(z) for z in I.combinations([ix[p] for p in I.combinations(q,2)],2)) if x])
    for z in V:
        for q in I.combinations([p for p in V if p!=z],cap+1): neg([e(z,q[0],z,w) for w in q[1:]])
    for p,q in E:
        for Z in I.combinations([z for z in V if z not in (p,q)],4): neg([e(z,p,z,q) for z in Z])
    for z,w in I.combinations(V,2):
        o=[p for p in V if p not in (z,w)]
        for t in I.combinations(o,3): neg([e(x,t[0],x,t[i]) for x in (z,w) for i in (1,2)])
        for (p,q),(u,v) in I.combinations(list(I.combinations(o,2)),2):
            if len({p,q,u,v})==4:
                L=[e(z,p,z,q),e(w,p,w,q),e(z,u,z,v),e(w,u,w,v)]; neg(L,[e(p,u,q,v)]); neg(L,[e(p,v,q,u)])
    for k in cr:
        if k!=ix[a,b]: C.append([le[k,ix[a,b]]])
    for p in V:
        if p in (a,b): continue
        L=[e(p,a,p,b)] + ([e(p,b,a,b)] if cid[p]!=1 else []) + ([e(p,a,a,b)] if cid[p]!=0 else [])
        C.extend([-x] for x in L if x)
    if 'share' not in drop:
        for c,d in I.combinations(K[2],2): C.append([e(c,x,d,y) for x in (a,b) for y in (a,b)])
    t=time.time(); S=Solver(name,bootstrap_with=C); r=S.solve(); S.delete(); print('sizes',ns,name,'left out',drop,'SAT' if r else 'UNSAT','clauses',len(C),'%.0f s'%(time.time()-t),flush=True); return r
def test(num=2000):
    rnd=random.Random(1); e=lambda x: (math.cos(math.radians(x)),math.sin(math.radians(x))); ok=True
    def form(n):
        s=rnd.random(); q=rnd.random()
        if n==3: t=60 if s<.2 else rnd.uniform(1,179); return [(0,0),e(0),e(t)]
        if s<.4: t=rnd.choice((30,60,120,150)) if q<.4 else rnd.uniform(1,179); return [(0,0),e(0),e(t),e(-t)]
        if s<.8: t=rnd.choice((30,45)) if q<.4 else rnd.uniform(1,45); c,z=e(t); return [(c,0),(-c,0),(0,z),(0,-z)]
        return [e(72*k) for k in range(4)]
    for ty in 'XYC':
        for n in (3,4):
            T={}; prs=list(I.combinations(range(n),2)); th,dr=FR[ty]
            for v,cl in table(ty,n): T.setdefault(v,set()).add(frozenset(frozenset(g) for g in cl))
            for turn in (0,40):
                miss=0
                for _ in range(num):
                    P=form(n); u=rnd.uniform(0,360); d=rnd.uniform(*dr); k=rnd.randrange(n) if ty!='C' else 0; P=[P[k]]+P[:k]+P[k+1:]; v=[]; D={}
                    for f in (0,1):
                        for i,j in prs:
                            a=(math.degrees(math.atan2(P[j][1]-P[i][1],P[j][0]-P[i][0]))+u-f*(d+turn))%360; s=[min(abs(a-m),360-abs(a-m)) for m in (0,90,180,270)]; w=(90-th[f],th[f])*2; v.append(next(z for z in range(4) if s[z]<=w[z]))
                    for i,j in prs: D.setdefault(round(math.dist(P[i],P[j]),9),[]).append((i,j))
                    miss+=frozenset(frozenset(g) for g in D.values()) not in T.get(tuple(v),())
                print('test: cluster',{'X':'a','Y':'b','C':'C'}[ty],'points',n,'axis turned by',turn,'sets',num,'not in the list',miss,flush=True); ok&=(miss==0) if turn==0 else True; tm=miss if turn else 0; TOT[0]+=tm
    return ok and TOT[0]>0
TOT=[0]
if __name__=='__main__':
    if sys.argv[1:]==['controls']: ok=all([solve((4,3,4),(d,)) for d in ('mono','monge','tame')])
    elif sys.argv[1:]==['test']: ok=test()
    else: ok=not any([solve(ns) for ns in ((4,3,4),(3,4,4),(4,4,4))]+[solve((4,4,4),name='glucose4')])
    print('RESULT','as expected' if ok else 'NOT AS EXPECTED'); sys.exit(0 if ok else 1)
