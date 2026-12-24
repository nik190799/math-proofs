# Regular pentagon with its centre: search over linear subspaces in exact arithmetic over Q(sqrt5), then all real solutions in balls. usage: exact_pairs.py TYPE
# S contains regular pentagon k_i (unit circle) + centre O. z,z' off the 5 axes, off the unit circle, != O.
# unknown row: a=z.k0,b=z.k1,R=|z|^2,a',b',R',W=|zz'|^2,1
import sys,itertools,time
from flint import fmpq,fmpq_poly,fmpz_poly,arb,acb,ctx
ctx.prec=400
class Q:
    __slots__=('a','b')          # a+b*sqrt5
    def __init__(s,a,b=0): s.a=fmpq(a) if isinstance(a,int) else a; s.b=fmpq(b) if isinstance(b,int) else b
    def __add__(s,o): return Q(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Q(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Q(s.a*o.a+5*s.b*o.b,s.a*o.b+s.b*o.a)
    def __bool__(s): return s.a!=0 or s.b!=0
    def inv(s): n=s.a*s.a-5*s.b*s.b; return Q(s.a/n,-s.b/n)
    def __eq__(s,o): return s.a==o.a and s.b==o.b
    def __hash__(s): return hash((s.a.p,s.a.q,s.b.p,s.b.q)) if hasattr(s.a,'p') and not callable(s.a.p) else hash((str(s.a),str(s.b)))
    def ball(s): return arb(s.a)+arb(s.b)*arb(5).sqrt()
Z=Q(0);I=Q(1);g=Q(fmpq(-1,2),fmpq(1,2))
def vadd(u,v):return [x+y for x,y in zip(u,v)]
def vsub(u,v):return [x-y for x,y in zip(u,v)]
def scal(c,u):return [c*x for x in u]
def unit(j):
    r=[Z]*8;r[j]=I;return r
one=unit(7);W=unit(6);zero=[Z]*8
T=[[unit(3*s),unit(3*s+1)] for s in(0,1)]
for s in(0,1):
    for i in range(2,5):T[s].append(vsub(scal(g,T[s][i-1]),T[s][i-2]))
    assert vsub(scal(g,T[s][4]),T[s][3])==T[s][0]
Rr=[unit(2),unit(5)]
D=[[vsub(vadd(Rr[s],one),scal(Q(2),T[s][i])) for i in range(5)] for s in(0,1)]
side=scal(Q(2)-g,one);diag=scal(Q(3)+g,one)
c=lambda i,j: side if (i-j)%5 in(1,4) else diag
def nrm(v):
    for x in v:
        if x: return tuple(scal(x.inv(),v))
    return tuple(v)
eqs=[];eid={};names=[]
def eq(u,v):
    w=nrm(vsub(u,v))
    if w not in eid: eid[w]=len(eqs);eqs.append(list(w))
    return eid[w]
# clause of a four-set = all pairs among its six squared distances (constant ones drop out)
cl=[]
def clause(ds):
    s=set()
    for u,v in itertools.combinations(ds,2):
        w=vsub(u,v)
        if not any(w[:7]):
            assert w[7]; continue
        s.add(eq(u,v))
    return s
for i,j in itertools.combinations(range(5),2):cl.append(clause([W,D[0][i],D[0][j],D[1][i],D[1][j],c(i,j)]))
for i in range(5):cl.append(clause([W,Rr[0],Rr[1],one,D[0][i],D[1][i]]))
X=set()
for s in(0,1):
    for i,j in itertools.combinations(range(5),2):X.add(eq(D[s][i],D[s][j]))
    for i in range(5):X.add(eq(D[s][i],zero))
    X.add(eq(Rr[s],one));X.add(eq(Rr[s],zero))
X.add(eq(W,zero))
CASE=sys.argv[1] if len(sys.argv)>1 else 'off'   # off | same | adj | far | mix
# axis of k_i: pairs (i+1,i-1),(i+2,i-2) have equal distances
# types: off / a<i> (on the axis of k_i) ; prefix u = on the unit circle (R=1), ua<i> is the antipode -k_i
TY={'off':('off','off'),'same':('a0','a0'),'adj':('a0','a1'),'far':('a0','a2'),'mix':('a0','off')}.get(CASE) or tuple(CASE.split('-'))
axis=[int(t[-1]) if t[-1].isdigit() else None for t in TY];un=[t[0]=='u' for t in TY]
start=[]
for s in(0,1):
    if axis[s] is not None:
        i=axis[s];start.append(vsub(T[s][(i+1)%5],T[s][(i-1)%5]))
        for k in(1,2):X.discard(eid[nrm(vsub(D[s][(i+k)%5],D[s][(i-k)%5]))])
for s in(0,1):
    if un[s]:
        X.discard(eid[nrm(vsub(Rr[s],one))]);start.append(vsub(Rr[s],one))
        if axis[s] is not None:start.append(vadd(T[s][axis[s]],one))
cl=[sorted(x-X) for x in cl]
ce=sorted(set().union(*cl));print(CASE,'equations',len(ce),'excluded',len(X),'clauses',[len(x) for x in cl],flush=True)
same=[vsub(unit(j),unit(j+3)) for j in range(3)]
def red(f,v):
    for p,r in f:
        k=v[p]
        if k:
            v=[x-k*y if y else x for x,y in zip(v,r)]
    return v
def state(f,v):
    v=red(f,v)
    if any(v[:7]):return 2
    return 1 if v[7] else 0
def add(f,v):
    v=red(f,v);p=next((j for j in range(7) if v[j]),None)
    if p is None:return None if v[7] else f
    v=scal(v[p].inv(),v);h=[]
    for q,r in f:
        k=r[p];h.append((q,[x-k*y if y else x for x,y in zip(r,v)] if k else r))
    h.append((p,v));h.sort(key=lambda t:t[0]);return h
key=lambda f:tuple(x for _,r in f for x in r)
perms=[]
for sw in(0,1):
    for rf in(1,-1):
        for k in range(5):
            m=[]
            for s in(0,1):m+= [T[s^sw][k%5],T[s^sw][(k+rf)%5],Rr[s^sw]]
            perms.append(m+[W,one])
def act(f,m):
    h=[]
    for _,r in f:
        v=zero
        for j in range(8):
            if r[j]:v=vadd(v,scal(r[j],m[j]))
        h=add(h,v)
    return h
# polynomials in the free coordinates: dict exponent->Q
def pmul(p,q):
    r={}
    for a,x in p.items():
        for b,y in q.items():
            e=tuple(i+j for i,j in zip(a,b));r[e]=r.get(e,Z)+x*y
    return {e:x for e,x in r.items() if x}
def padd(p,q,k=I):
    r=dict(p)
    for e,x in q.items():r[e]=r.get(e,Z)+k*x
    return {e:x for e,x in r.items() if x}
perms=perms if TY[0]==TY[1] and axis==[None,None] else perms[:10] if axis==[None,None] else perms[:1]
def param(f):
    piv={p for p,_ in f};fr=[j for j in range(7) if j not in piv];n=len(fr);e0=(0,)*n
    co=[None]*7
    for k,j in enumerate(fr):co[j]={tuple(int(i==k) for i in range(n)):I}
    for p,r in f:
        d={e0:Z-r[7]}
        for j in fr:d=padd(d,co[j],Z-r[j])
        co[p]={e:x for e,x in d.items() if x}
    return n,co
def lin(row,co,n):
    d={(0,)*n:row[7]}
    for j in range(7):
        if row[j]:d=padd(d,co[j],row[j])
    return {e:x for e,x in d.items() if x}
def quads(f):
    n,co=param(f);t=[[lin(T[s][i],co,n) for i in range(5)] for s in(0,1)]
    def dot(a,b):
        r={}
        for i in range(5):r=padd(r,pmul(t[a][i],t[b][i]),Q(fmpq(2,5)))
        return r
    q=[padd(dot(0,0),co[2],Q(-1)),padd(dot(1,1),co[5],Q(-1)),padd(padd(padd(co[6],co[2],Q(-1)),co[5],Q(-1)),dot(0,1),Q(2))]
    return n,co,[x for x in q if x]
def elim(qs,n,Dg,var):
    """row space of all multiples of qs up to degree Dg; returns least-degree element depending on var only (or None)"""
    mons=[e for e in itertools.product(range(Dg+1),repeat=n) if sum(e)<=Dg]
    pure=lambda e:all(x==0 for i,x in enumerate(e) if i!=var)
    mons.sort(key=lambda e:(pure(e),-sum(e),e if not pure(e) else ()))
    # pure ones last, by decreasing degree
    rank={e:i for i,e in enumerate(mons)};rows={}
    best=None
    for q in qs:
        dq=max(map(sum,q))
        for m in mons:
            if sum(m)+dq>Dg:continue
            v={rank[tuple(a+b for a,b in zip(e,m))]:x for e,x in q.items()}
            while v:
                l=min(v)
                if l not in rows:
                    k=v[l].inv();rows[l]={i:k*x for i,x in v.items()};break
                k=v[l]
                for i,x in rows[l].items():
                    y=v.get(i,Z)-k*x
                    if y:v[i]=y
                    else:v.pop(i,None)
    L=[l for l in rows if pure(mons[l])]
    if not L:return None
    l=max(L);r=rows[l];return {mons[i][var]:x for i,x in r.items()}
def realroots(p):
    d=max(p)
    if d==0:return []
    A=fmpq_poly([p.get(i,Z).a for i in range(d+1)]);B=fmpq_poly([p.get(i,Z).b for i in range(d+1)])
    N=A*A-5*B*B
    F=fmpz_poly([int((N[i]*N.denom()).p) for i in range(N.degree()+1)])
    out=[]
    for h,_ in F.factor()[1]:
        for z in (h.complex_roots()):
            z=z[0]
            if z.imag.contains(0):
                x=z.real;v=arb(0)
                for i in range(d,-1,-1):v=v*x+(p[i].ball() if i in p else arb(0))
                if v.contains(0):out.append(x)
    return out
def ev(p,x):
    s=arb(0)
    for e,k in p.items():
        t=k.ball()
        for i,a in enumerate(e):
            if a:t*=x[i]**a
        s+=t
    return s
def minform(f,L):
    """polynomial in the ideal of the flat, in the linear form L (nonconstant on the flat) alone"""
    n,co,qs=quads(f);l=lin(L,co,n);j=next(i for i in range(n) if l.get(tuple(int(a==i) for a in range(n)),Z))
    E=lambda i:tuple(int(a==i) for a in range(n))
    k=l[E(j)].inv();sub={E(j):k}
    for e,x in l.items():
        if e!=E(j):sub=padd(sub,{e:x},Z-k)
    new=[]
    for q in qs:
        r={}
        for e,x in q.items():
            m={(0,)*n:x}
            for i,a in enumerate(e):
                for _ in range(a):m=pmul(m,sub if i==j else {E(i):I})
            r=padd(r,m)
        if r:new.append(r)
    for Dg in range(2,9):
        p=elim(new,n,Dg,j)
        if p is not None:return p
def certified_excluded(f,x):
    """True if some excluded linear form is proved to vanish exactly at the solution x"""
    for e in X:
        L=eqs[e];v=arb(0)
        for j in range(7):v+=L[j].ball()*x[j]
        v+=L[7].ball()
        if not v.contains(0):continue
        if state(f,L)==0:return True
        p=minform(f,L)
        if p is None or 0 in p:continue          # 0 is not a root (or unknown)
        m=min(p);q={i-m:c for i,c in p.items()}
        if all(not r.contains(0) and not r.overlaps(v) for r in (realroots(q) if max(q)>0 else [])):return True
    return False
def orbit_map(f):
    """pi in D5 with z.k_i = z'.k_pi(i) for all i and |z|=|z'| identically on the flat"""
    if state(f,vsub(Rr[0],Rr[1])):return None
    for rf in(1,-1):
        for k in range(5):
            if all(state(f,vsub(T[0][i],T[1][(k+rf*i)%5]))==0 for i in range(5)):return (rf,k)
def solve(f):
    """list of balls for all real points of the flat on the three quadrics (superset); None if not shown finite"""
    n,co,qs=quads(f)
    if n==0:return [] if qs else [[ev(k,()) for k in co]]
    if not qs:return None
    for q in qs:
        if max(map(sum,q))==0:return []
    rt=[]
    for var in range(n):
        for Dg in range(2,9):
            p=elim(qs,n,Dg,var)
            if p is not None:break
        else:return None
        r=realroots(p)
        if not r:return []
        rt.append(r)
    out=[]
    for x in itertools.product(*rt):
        if all(ev(q,x).contains(0) for q in qs):out.append([ev(k,x) if k else arb(0) for k in co])
    return out
if __name__=='__main__':
    import pickle
    t0=time.time();f0=[]
    for v in start:f0=add(f0,v)
    cur=[f0];term=[];lowdead=0
    for r in range(8):
        seen=set();nx=[];nt=0;nd=0
        for f in cur:
            st={e:state(f,eqs[e]) for e in ce};best=None
            for C in cl:
                if any(st[e]==0 for e in C):continue
                o=[e for e in C if st[e]==2]
                if best is None or len(o)<len(best):best=o
            if best is None:term.append(f);nt+=1;continue
            for e in best:
                h=add(f,eqs[e])
                if len(h)<=3+sum(un) and len(perms)>1:
                    ks=[act(h,m) for m in perms]
                    if any(key(k) in seen for k in ks):continue
                k=key(h)
                if k in seen:continue
                seen.add(k)
                if any(state(h,eqs[x])==0 for x in X) or all(state(h,v)==0 for v in same):nd+=1;continue
                if len(h)>=6:
                    n,co,qs=quads(h)
                    if n==0 and qs:nd+=1;continue
                    if n==1 and qs:
                        p=elim(qs,1,4,0)
                        if p is not None and max(p)==0:nd+=1;continue
                nx.append(h)
        print('rank',r,'flats',len(cur),'terminal',nt,'next',len(nx),'dead',nd,round(time.time()-t0),'s',flush=True);cur=nx
    sols=[];fams=[];ne=0
    for f in term:
        r=solve(f)
        if r is None:
            fams.append((7-len(f),orbit_map(f),[(p,[(str(x.a),str(x.b)) for x in v]) for p,v in f]));continue
        for x in r:
            if certified_excluded(f,x):ne+=1
            else:sols.append(x)
    print('terminal flats',len(term),'; families',[x[:2] for x in fams],'; real solutions kept',len(sols),', certified excluded',ne,round(time.time()-t0),'s',flush=True)
    assert all(x.rad()<1e-90 for v in sols for x in v)
    pickle.dump(([[x.mid().str(100,radius=False) for x in v] for v in sols],fams),open('sols_'+CASE+'.pkl','wb'))
