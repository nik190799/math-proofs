# Claim C11, second program: another encoding of the rules (W1) to (W8) of Section 8.1 (equality of distances as an equivalence relation, with a separate order).
# It shares no code with first/short_arc.py.  Points are numbered class by class, by angle inside a class; class 0 is {p1,p2,p3,p4}.
import itertools, sys, time
from pysat.solvers import Solver
C=itertools.combinations
class Enc:
    def __init__(s,sizes=(3,3,3,3),order=True,trans=True):
        s.n=sum(sizes); s.cls=[i for i,k in enumerate(sizes) for _ in range(k)]
        n=s.n; s.P=list(C(range(n),2)); s.ix={p:i for i,p in enumerate(s.P)}
        s.m=len(s.P); s.nv=0; s.cl=[]; s.E={}; s.L={}
        for a,b in C(range(s.m),2): s.E[a,b]=s.new()
        s.order=order
        if order:
            for a,b in C(range(s.m),2): s.L[a,b]=s.new()   # d_a < d_b; then d_b < d_a means neither
        s.trans_eq()
        s.build(trans)
    def new(s): s.nv+=1; return s.nv
    def add(s,*c): s.cl.append(list(c))
    def pr(s,i,j): return s.ix[(i,j) if i<j else (j,i)]
    def e(s,a,b): return s.E[(a,b) if a<b else (b,a)]
    def d(s,i,j,k,l): return s.e(s.pr(i,j),s.pr(k,l))
    def eqa(s,z,p,q): return s.d(z,p,z,q)      # z equidistant from p,q
    def trans_eq(s):
        for a,b,c in C(range(s.m),3):
            x,y,z=s.E[a,b],s.E[b,c],s.E[a,c]
            s.add(-x,-y,z); s.add(-x,-z,y); s.add(-y,-z,x)
    def le(s,a,b): # clause for d_a <= d_b
        return [s.E[a,b],s.L[a,b]] if a<b else [-s.L[b,a]]
    def lt(s,a,b): # literals whose conjunction is d_a < d_b
        return [s.L[a,b]] if a<b else [-s.L[b,a],-s.E[b,a]]
    def nle(s,a,b): return s.lt(b,a)
    def build(s,trans):
        n=s.n; N=range(n); cls=s.cls; E=s.e; pr=s.pr
        for Q in C(N,4):
            ps=[pr(i,j) for i,j in C(Q,2)]
            s.add(*[E(a,b) for a,b in C(ps,2)])
            s.add(*[-E(ps[0],b) for b in ps[1:]])           # not all six equal
        for T in C(N,3):
            i,j,k=T; ps=[pr(i,j),pr(i,k),pr(j,k)]
            if len({cls[t] for t in T})==3: s.add(*[E(a,b) for a,b in C(ps,2)])
            cen=[z for z in N if z not in T]
            if len({cls[t] for t in T})==1:
                for z in cen: s.add(-s.eqa(z,i,j),-s.eqa(z,j,k))   # O is the only centre
            else:
                for z,w in C(cen,2): s.add(-s.eqa(z,i,j),-s.eqa(z,j,k),-s.eqa(w,i,j),-s.eqa(w,j,k))
        for z in N:
            for F in C([p for p in N if p!=z],5): s.add(*[-s.eqa(z,F[0],f) for f in F[1:]])
        for p,q in s.P:
            o=[z for z in N if z not in(p,q)]
            k=3 if cls[p]==cls[q] else 4
            for F in C(o,k): s.add(*[-s.eqa(z,p,q) for z in F])
        # same bisector
        for (p,q),(u,v) in C(s.P,2):
            D={p,q,u,v}
            if len(D)<4: continue
            both=cls[p]==cls[q] and cls[u]==cls[v]
            zs=[z for z in N if z not in D]
            for A in C(zs,1 if both else 2):
                pre=[-s.eqa(z,p,q) for z in A]+[-s.eqa(z,u,v) for z in A]
                s.mir(pre,p,q,u,v,[z for z in zs if z not in A])
        # classes: middle point
        byc={}
        for i in N: byc.setdefault(cls[i],[]).append(i)
        for c in byc.values():
            for p1,p2,p3 in C(c,3):
                big=pr(p1,p3)
                s.add(-E(big,pr(p1,p2))); s.add(-E(big,pr(p2,p3)))
                if s.order:
                    for y in (pr(p1,p2),pr(p2,p3)):
                        for l in s.lt(y,big): s.add(l)
        for c in byc.values():
            for i,j,k,l in C(c,4):
                s.add(-E(pr(i,l),pr(j,k)))
                x,y=E(pr(i,j),pr(k,l)),E(pr(i,k),pr(j,l)); s.add(-x,y); s.add(x,-y)
        s.base=byc[0]
        if s.order:
            for a,b in C(range(s.m),2): s.add(-s.E[a,b],-s.L[a,b])
            for a,b,c in itertools.permutations(range(s.m),3):  # transitivity
                s.add(*(s.nle1(a,b)+s.nle1(b,c)+s.le(a,c)))
            # q against class pairs p<p': |qp|<=|qp'| iff th_q <= mid(p,p')
            for c in byc.values():
               for p1,p2,p3 in C(c,3):
                for q in N:
                    if q in c: continue
                    a,b,g=pr(q,p1),pr(q,p2),pr(q,p3)
                    s.imp(a,b,a,g); s.imp(a,g,b,g)   # |qp1|<=|qp2| => |qp1|<|qp3|; |qp1|<=|qp3| => |qp2|<|qp3|
    def nle1(s,a,b): # negation of d_a <= d_b, by an auxiliary variable for d_a <= d_b
        return [-s.leq(a,b)]
    G=None
    def leq(s,a,b):
        if a>b: return -s.L[b,a]
        if s.G is None: s.G={}
        if (a,b) not in s.G:
            g=s.new(); s.G[a,b]=g; x,y=s.E[a,b],s.L[a,b]
            s.add(-g,x,y); s.add(g,-x); s.add(g,-y)
        return s.G[a,b]
    def imp(s,a,b,c,d): # a<=b => c<d
        s.add(-s.leq(a,b),-s.leq(d,c))
    def mir(s,pre,p,q,u,v,zs):
        s.add(*pre,s.d(p,u,q,v)); s.add(*pre,s.d(p,v,q,u))
        for z in zs:
            s.add(*pre,-s.eqa(z,p,q),s.eqa(z,u,v)); s.add(*pre,s.eqa(z,p,q),-s.eqa(z,u,v))
    def solve(s,name='cadical153',assum=[]):
        S=Solver(name,bootstrap_with=s.cl); t=time.time(); r=S.solve(assumptions=assum); s.time=time.time()-t
        s.model=S.get_model() if r else None; s.S=S; return r
def run(sizes,pat,name):
    e=Enc(sizes)
    if pat:
        p1,p2,p3,p4=e.base
        x,y={'sym':((p1,p2),(p3,p4)),'out':((p1,p2),(p2,p3)),'in':((p3,p4),(p1,p3))}[pat]; e.add(e.d(*x,*y))
        if pat=='sym':   # no point of W on the free line
            for q in range(e.n):
                if q not in e.base: e.add(-e.eqa(q,p1,p4)); e.add(-e.eqa(q,p2,p3))
        else: e.add(-e.d(p1,p2,p3,p4))
    return e.solve(name),e.time
if __name__=='__main__':
    ok=True
    for name in ('cadical153','glucose4'):
        for pat in ('sym','out','in'):
            r,t=run((4,2,2,1),pat,name); ok&=not r; print('4,2,2,1',pat,name,'SAT' if r else 'UNSAT','%.1f s'%t,flush=True)
    for sizes in ((4,4,4),(4,4,3),(4,4,2)):
        for pat in ('sym','out','in'):
            for name in (('cadical153','glucose4') if sizes==(4,4,4) else ('cadical153',)):
                r,t=run(sizes,pat,name); ok&=not r; print(','.join(map(str,sizes)),pat,name,'SAT' if r else 'UNSAT',flush=True)
    for sizes in ((4,3,2),(4,4,1)):
        r,t=run(sizes,'',"cadical153"); ok&=r; print('control',sizes,'SAT' if r else 'UNSAT',flush=True)
    print('RESULT','no set with class sizes (4,2,2,1) or (4,4,4)' if ok else 'FAILED'); sys.exit(0 if ok else 1)
