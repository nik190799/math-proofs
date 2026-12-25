# twoc_second.py: the finite step of Lemma 39 (two clusters), second program; shares no code with twoc.py.
#   python3 twoc_second.py main RUP   K = 4: every orientation class UNSAT by CaDiCaL and Glucose, every Glucose refutation checked by RUP (compiled ../rup.cpp)
#   python3 twoc_second.py controls   K = 3 and dropped rules: which of them are satisfiable
#   python3 twoc_second.py real       the geometric rules on real positions (floating point), with two planted errors
# X = isosceles 5-set (fixed shape, orientation class) on the left, Z = K points on the right; TH = 17.8 degrees bounds the angle of a line that meets both discs.
# Variables: E = equality of two distances (an equivalence relation); N(c;p,q): |cp| < |cq| for distances across; L: order of two distances of one kind;
# U(z,w): w steeply above z; R(z,w): w flat to the right of z.
import sys,math,itertools as I,random,subprocess,tempfile,os
from pysat.solvers import Solver
S5=[(0,0)]+[(math.cos(math.pi/2*i),math.sin(math.pi/2*i)) for i in range(4)]
PG=[(math.cos(2*math.pi/5*i),math.sin(2*math.pi/5*i)) for i in range(5)]
SHAPES={'S5':S5,'P5':PG,'P4':[(0,0)]+PG[:4]}
def rot(P,f): c,s=math.cos(f),math.sin(f); return [(c*x-s*y,s*x+c*y) for x,y in P]
def state(p,q,th):
    "U+ : q steeply above p, U-: below, R+: q flat to the right, R-"
    t=math.degrees(math.atan2(q[1]-p[1],q[0]-p[0]))
    if abs(t-90)<=th: return 'U+'
    if abs(t+90)<=th: return 'U-'
    return 'R+' if abs(t)<90 else 'R-'
class CNF:
    def __init__(s): s.n=0; s.c=[]; s.v={}
    def var(s,k):
        if k not in s.v: s.n+=1; s.v[k]=s.n
        return s.v[k]
def dist(P,i,j): return math.hypot(P[i][0]-P[j][0],P[i][1]-P[j][1])
def enc(XP,k,th,drop=()):
    F=CNF(); X=list(range(5)); Z=list(range(5,5+k)); V=X+Z
    ed=[frozenset(e) for e in I.combinations(V,2)]; pos={e:i for i,e in enumerate(ed)}
    kind=lambda e:len(e&set(X))   # 2 inside X, 1 cross, 0 inside Z
    def Eq(d,e):
        i,j=sorted((pos[d],pos[e])); return F.var(('E',i,j))
    for d,e in I.combinations(ed,2):
        kd,ke=kind(d),kind(e)
        if (kd==1)!=(ke==1): F.c.append([-Eq(d,e)])
        if kd==2 and ke==2:
            a=dist(XP,*d); b=dist(XP,*e); F.c.append([Eq(d,e) if abs(a-b)<1e-9 else -Eq(d,e)])
    for d,e,f in I.combinations(ed,3):
        a,b,c=Eq(d,e),Eq(e,f),Eq(d,f); F.c+=[[-a,-b,c],[-a,-c,b],[-b,-c,a]]
    d_=lambda p,q:frozenset((p,q))
    Nn=lambda c,p,q:F.var(('N',c,p,q))   # |cp|<|cq|
    def fan(c,Q):
        for p,q in I.combinations(Q,2):
            a,b,e=Nn(c,p,q),Nn(c,q,p),Eq(d_(c,p),d_(c,q)); F.c+=[[a,b,e],[-a,-b],[-a,-e],[-b,-e]]
        for p,q,r in I.permutations(Q,3):
            F.c+=[[-Nn(c,p,q),-Nn(c,q,r),Nn(c,p,r)],[-Nn(c,p,q),-Eq(d_(c,q),d_(c,r)),Nn(c,p,r)],[-Eq(d_(c,p),d_(c,q)),-Nn(c,q,r),Nn(c,p,r)]]
    for z in Z: fan(z,X)
    for x in X: fan(x,Z)
    U=lambda z,w:F.var(('U',z,w)); R=lambda z,w:F.var(('R',z,w))
    for z,w in I.combinations(Z,2):
        L=[U(z,w),U(w,z),R(z,w),R(w,z)]; F.c.append(L); F.c+=[[-a,-b] for a,b in I.combinations(L,2)]
    for z,w,y in I.permutations(Z,3):
        F.c+=[[-U(z,w),-U(w,y),U(z,y)],[-R(z,w),-R(w,y),R(z,y)]]
        if 'chain' not in drop: F.c+=[[-U(z,w),-U(w,y),-Eq(d_(z,y),d_(z,w))],[-U(z,w),-U(w,y),-Eq(d_(z,y),d_(w,y))]]
    d2=lambda p,q:frozenset((p,q))
    # strict order '<' on the cross distances and on the distances inside Z (acyclic, compatible with equality)
    if 'order' not in drop:
        for grp in ([e for e in ed if kind(e)==1],[e for e in ed if kind(e)==0]):
            def name(d,e):
                if kind(d)==1 and d&e:
                    c,=d&e; p,=d-e; q,=e-d; return Nn(c,p,q)
                return F.var(('L',pos[d],pos[e]))
            for d,e in I.combinations(grp,2):
                a,b,q=name(d,e),name(e,d),Eq(d,e); F.c+=[[a,b,q],[-a,-b],[-a,-q],[-b,-q]]
            for d,e,f in I.permutations(grp,3):
                F.c+=[[-name(d,e),-name(e,f),name(d,f)],[-name(d,e),-Eq(e,f),name(d,f)],[-Eq(d,e),-name(e,f),name(d,f)]]
        if 'chain' not in drop:
            for z,w,y in I.permutations(Z,3): F.c+=[[-U(z,w),-U(w,y),name(d2(z,w),d2(z,y))],[-U(z,w),-U(w,y),name(d2(w,y),d2(z,y))]]
    if 'refl' not in drop:   # c,e both on bis(p,q) and bis(r,t): reflection in ce
        for c,e in I.combinations(V,2):
            O=[z for z in V if z not in(c,e)]
            for p,q in I.combinations(O,2):
                for r,t in I.permutations([z for z in O if z not in(p,q)],2):
                    if p<min(r,t):
                        h=[-Eq(d2(c,p),d2(c,q)),-Eq(d2(e,p),d2(e,q)),-Eq(d2(c,r),d2(c,t)),-Eq(d2(e,r),d2(e,t))]
                        F.c.append(h+[Eq(d2(p,r),d2(q,t))])
    geo=len(F.c)
    if 'mono' not in drop:
        for z,w in I.permutations(Z,2):
            for x in X: F.c.append([-R(z,w),Nn(x,z,w)])
        for p,q in I.permutations(X,2):
            if state(XP[p],XP[q],th)=='R+':
                for z in Z: F.c.append([Nn(z,q,p)])
    if 'monge' not in drop:
        for p,q in I.permutations(X,2):
            if state(XP[p],XP[q],th)=='U+':     # q above p; w above z: |pw|<=|pz| -> |qw|<|qz|
                for z,w in I.permutations(Z,2): F.c.append([-U(z,w),Nn(p,z,w),Nn(q,w,z)])
    # tame + not all equal
    for Q in I.combinations(V,4):
        es=[frozenset(t) for t in I.combinations(Q,2)]
        F.c.append([Eq(a,b) for a,b in I.combinations(es,2)])
        F.c.append([-Eq(es[0],b) for b in es[1:]])
    if 'h1' not in drop:
        for p,q in I.combinations(V,2):
            O=[z for z in V if z not in(p,q)]
            for T in I.combinations(O,4): F.c.append([-Eq(d_(t,p),d_(t,q)) for t in T])
        for c in V:
            for T in I.combinations([z for z in V if z!=c],5): F.c.append([-Eq(d_(c,T[0]),d_(c,t)) for t in T[1:]])
    if 'cent' not in drop:       # one circumcentre; and 31(c)
        for c,e in I.combinations(V,2):
            for T in I.combinations([z for z in V if z not in(c,e)],3):
                F.c.append([-Eq(d_(g,T[0]),d_(g,t)) for g in(c,e) for t in T[1:]])
    if '31c' not in drop:
        for z in Z:
            for T in I.combinations(X,3): F.c.append([-Eq(d_(z,T[0]),d_(z,t)) for t in T[1:]])
    return F
def classes(name,th):
    P=SHAPES[name]; cr=set()
    for p,q in I.combinations(P,2):
        t=math.degrees(math.atan2(q[1]-p[1],q[0]-p[0]))
        for s in (90+th,90-th,-90+th,-90-th): cr.add(round((s-t)%360,7)%360)
    cr=sorted(cr); g=[(b-a)%360 for a,b in zip(cr,cr[1:]+cr[:1])]
    return [(a+h/2)%360 for a,h in zip(cr,g)],min(g)
def run(k,th,drop=(),solv=('cadical153','glucose4'),rup=None):
    out=[]; sat=0; ver=0; tot=0
    for nm in SHAPES:
        cl,g=classes(nm,th); r=[]
        for f in cl:
            F=enc(rot(SHAPES[nm],math.radians(f)),k,th,drop); a=[]; tot+=1
            for s in solv:
                wp=rup is not None and s.startswith('glucose')
                with Solver(name=s,bootstrap_with=F.c,with_proof=wp) as S:
                    a.append(S.solve())
                    if wp and not a[-1]:
                        with tempfile.TemporaryDirectory() as W:
                            x,y=os.path.join(W,'x.cnf'),os.path.join(W,'x.drup')
                            open(x,'w').write(f'p cnf {F.n} {len(F.c)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in F.c)); open(y,'w').write('\n'.join(S.get_proof())+'\n')
                            ver+=subprocess.run([rup,x,y],capture_output=True,text=True).stdout.startswith('VERIFIED')
            assert len(set(a))==1,(nm,f,a); r.append(a[0])
        sat+=r.count(True); out.append(f'{nm}: {len(r)} classes, smallest gap {g:.2f}, UNSAT {r.count(False)} SAT {r.count(True)}')
    print('K',k,'theta',th,'dropped',','.join(drop) or 'nothing','|',' ; '.join(out),'| refutations verified %d of %d'%(ver,tot) if rup else '',flush=True)
    return sat,ver,tot
def real(trials,th,L,r1,r2,plant=None,seed=1):
    "true positions: every geometric clause (all but tame/H1 ones) must hold"
    rnd=random.Random(seed); bad=0
    for _ in range(trials):
        nm=rnd.choice(list(SHAPES)); f=rnd.uniform(0,2*math.pi); r=r1*rnd.uniform(.3,1)
        X=[(r*x,r*y) for x,y in rot(SHAPES[nm],f)]; Z=[]
        while len(Z)<4:
            t,u=rnd.uniform(0,2*math.pi),r2*math.sqrt(rnd.random())
            if rnd.random()<.5 and Z: # near vertical/critical displacement from an old point
                b=rnd.choice(Z); t=math.radians(90+rnd.uniform(-1.2,1.2)*th); u=rnd.uniform(-r2,r2); q=(b[0]+u*math.cos(t),b[1]+u*math.sin(t))
                if math.hypot(q[0]-L,q[1])>r2: continue
            else: q=(L+u*math.cos(t),u*math.sin(t))
            Z.append(q)
        if plant=='side': Z=[(-x,y) for x,y in Z]
        P=X+Z; F=enc(X,4,th if plant!='cone' else th/6); ed=list(I.combinations(range(9),2)); val={}
        D=lambda i,j:math.hypot(P[i][0]-P[j][0],P[i][1]-P[j][1])
        t0=th if plant!='cone' else th/6
        for key,v in F.v.items():
            if key[0]=='E': a,b=ed[key[1]],ed[key[2]]; val[v]=abs(D(*a)-D(*b))<1e-9
            elif key[0]=='N': val[v]=D(key[1],key[2])<D(key[1],key[3])-1e-12
            elif key[0]=='L': val[v]=D(*ed[key[1]])<D(*ed[key[2]])-1e-12
            else: val[v]=state(P[key[1]],P[key[2]],t0)==key[0]+'+'
        for c in F.c:
            if not any(val[abs(l)]==(l>0) for l in c):
                if len(c)==15 and all(l>0 for l in c): continue   # tameness: not expected for random points
                bad+=1; break
    print('real positions',trials,'th',th,'L',L,'r',r1,r2,'plant',plant,'violating',bad,flush=True); return bad
if __name__=='__main__':
    m=sys.argv[1]; TH=17.8
    if m=='main':
        sat,ver,tot=run(4,TH,rup=sys.argv[2]); ok=sat==0 and ver==tot
        print('Lemma 39:','unsatisfiable in every orientation class, all refutations VERIFIED' if ok else 'NOT SHOWN')
    if m=='controls':
        ok=run(3,TH,solv=('cadical153',))[0]>0
        for d in ('mono','chain','cent'): ok=run(4,TH,(d,),('cadical153',))[0]>0 and ok
        print('RESULT','controls satisfiable' if ok else 'FAILED')
    if m=='real':
        ok=real(300,TH,15/32,.0625,.08)==0 and real(300,TH,1,.145,.0625)==0
        ok=real(300,TH,15/32,.0625,.08,'side')>0 and real(300,TH,15/32,.0625,.08,'cone')>0 and ok
        print('RESULT','ok' if ok else 'FAILED')
    sys.exit(0 if ok else 1)
