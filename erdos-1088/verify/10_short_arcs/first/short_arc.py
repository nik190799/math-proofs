# Claim C11: no set W as in Lemma 22 with class sizes (4,2,2,1).  Rules (W1) to (W8) of Section 8.1 as clauses; unknowns: for every two pairs of points of W
# whether their distances are equal, or which one is smaller.  Points are (class, number by angle inside the class); class 0 is {p1,p2,p3,p4}.
# usage: short_arc.py        the claim, with the solvers CaDiCaL and Glucose, and two controls that must be satisfiable
#        short_arc.py test   the geometric clauses on 120 plane sets (all must hold), and with two points exchanged (some must fail)
import sys,time,random,math
from itertools import combinations as C, permutations as PM
def build(sizes,pat=None,off=()):
    P=[(c,k) for c,s in enumerate(sizes) for k in range(s)]; n=len(P); R=range(n)
    prs=list(C(R,2)); ix={}
    for i,(a,b) in enumerate(prs): ix[a,b]=ix[b,a]=i
    m=len(prs); v=0; E={}; L={}
    for a,b in C(range(m),2):
        E[a,b]=E[b,a]=v+1; L[a,b]=v+2; L[b,a]=v+3; v+=3
    cl=[]; 
    def geo(*c): cl.append(('g',list(c)))
    def hyp(*c): cl.append(('h',list(c)))
    def add(f,*c):
        if f not in off: cl.append((f,list(c)))
    for a,b in C(range(m),2):
        x,y,z=E[a,b],L[a,b],L[b,a]; geo(x,y,z); geo(-x,-y); geo(-x,-z); geo(-y,-z)
    for a,b,c in PM(range(m),3):
        geo(-L[a,b],-L[b,c],L[a,c]); geo(-L[a,b],-E[b,c],L[a,c]); geo(-E[a,b],-L[b,c],L[a,c])
        if a<c: geo(-E[a,b],-E[b,c],E[a,c])
    d=lambda i,j:ix[i,j]
    q=lambda z,i,j:E[ix[z,i],ix[z,j]]
    cls=[[i for i in R if P[i][0]==c] for c in range(len(sizes))]; co=lambda i:P[i][0]
    for T in C(R,4): hyp(*[E[x,y] for x,y in C([d(*e) for e in C(T,2)],2)])            # tame
    for T in C(R,3):
        if len({co(i) for i in T})==3: hyp(*[E[x,y] for x,y in C([d(*e) for e in C(T,2)],2)])  # tame, with O
    for T in C(R,4):
        e=[d(*x) for x in C(T,2)]; geo(*[-E[e[0],x] for x in e[1:]])
    for z in R:
        for F in C([i for i in R if i!=z],5): hyp(*[-q(z,F[0],f) for f in F[1:]])      # at most 4 points on a circle about z
    for i,j in C(R,2):
        for F in C([z for z in R if z not in(i,j)],3 if co(i)==co(j) else 4): hyp(*[-q(z,i,j) for z in F])  # at most 3 points of S on a line
    for T in C(R,3):                                                              # one circumcentre
        o=[z for z in R if z not in T]; i,j,k=T
        if co(i)==co(j)==co(k):
            for z in o: geo(-q(z,i,j),-q(z,j,k))
        else:
            for z,w in C(o,2): geo(-q(z,i,j),-q(z,j,k),-q(w,i,j),-q(w,j,k))
    for (i,j),(k,l) in C(prs,2):                                                  # equal bisectors
        if len({i,j,k,l})<4: continue
        o=[z for z in R if z not in(i,j,k,l)]
        ob=co(i)==co(j) and co(k)==co(l)
        for A in C(o,1 if ob else 2):
            pre=[-q(z,i,j) for z in A]+[-q(z,k,l) for z in A]
            geo(*pre,E[d(i,k),d(j,l)]); geo(*pre,E[d(i,l),d(j,k)])
            for z in o:
                if z not in A: geo(*pre,-q(z,i,j),q(z,k,l)); geo(*pre,q(z,i,j),-q(z,k,l))
    for c in cls:
        for i,j,k in C(c,3):
            geo(L[d(i,j),d(i,k)]); geo(L[d(j,k),d(i,k)])
            for z in R:
                if z not in c: geo(L[d(z,j),d(z,i)],L[d(z,j),d(z,k)])              # unimodal along the arc
        for i,j,k,l in C(c,4):
            geo(L[d(j,k),d(i,l)])
            for s,t in((E,E),(L,L)):
                a,b=s[d(i,j),d(k,l)],t[d(i,k),d(j,l)]; geo(-a,b); geo(a,-b)
            # nested pairs: z on bis(i,l) and bis(j,k) iff sym
            for z in R:
                if z not in c:
                    geo(-q(z,i,l),-q(z,j,k),E[d(i,j),d(k,l)]); geo(-q(z,i,j),-q(z,k,l)); geo(-q(z,i,k),-q(z,j,l))
    if pat:
        a,b,c,e=cls[0]; f=lambda *x:cl.append(('p',list(x)))
        if pat=='sym':
            f(E[d(a,b),d(c,e)])
            for z in R:
                if z not in cls[0]: f(-q(z,a,e)); f(-q(z,b,c))
        else:
            f(-E[d(a,b),d(c,e)])
            f(E[d(a,b),d(b,c)] if pat=='out' else E[d(c,e),d(a,c)])
    return P,prs,E,L,cl,v
def solve(sizes,pat,off=(),name='cadical153'):
    from pysat.solvers import Solver
    P,prs,E,L,cl,v=build(sizes,pat,off); S=Solver(name,bootstrap_with=[c for f,c in cl if f not in off]); return S.solve()
def main():
    ok=True
    for name in ('cadical153','glucose4'):
        for pat in ('sym','out','in'):
            t=time.time(); r=solve((4,2,2,1),pat,name=name); ok&=not r; print('4,2,2,1',pat,name,'SAT' if r else 'UNSAT','%.1f s'%(time.time()-t),flush=True)
    for sizes in ((4,4,4),(4,4,3),(4,4,2)):
        for pat in ('sym','out','in'):
            for name in (('cadical153','glucose4') if sizes==(4,4,4) else ('cadical153',)):
                r=solve(sizes,pat,name=name); ok&=not r; print(','.join(map(str,sizes)),pat,name,'SAT' if r else 'UNSAT',flush=True)
    for sizes in ((4,3,2),(4,4,1)):
        r=solve(sizes,None); ok&=r; print('control',sizes,'SAT' if r else 'UNSAT',flush=True)
    print('RESULT','no set with class sizes (4,2,2,1) or (4,4,4)' if ok else 'FAILED'); sys.exit(0 if ok else 1)
def test():
    random.seed(5); bad=0; N=0; badsw=0; eqs=0
    for it in range(120):
        sizes=random.choice([(4,3),(4,2,1),(4,4),(3,2,2),(4,1,1,1),(4,3,1)]); st=random.choice([.05,.1,.15]); pts=[]
        rad=[1,1/math.cos(st),math.cos(st),1/math.cos(2*st),2*math.cos(st)-1 if st<.2 else 1.1,1.07,.93]; rad=random.sample(rad,len(sizes))
        for s,r in zip(sizes,rad):
            for a in sorted(random.sample(range(-3,4),s)): pts.append((r*math.cos(a*st),r*math.sin(a*st)))
        def test(pts):
            P,prs,E,L,cl,v=build(sizes); D=[math.dist(pts[a],pts[b]) for a,b in prs]; val=[None]*(v+1)
            for a,b in PM(range(len(D)),2):
                if a<b: val[E[a,b]]=abs(D[a]-D[b])<1e-9
                L_=D[a]<D[b]-1e-9; val[L[a,b]]=L_
            return sum(1 for f,c in cl if f=='g' and not any(val[abs(x)]==(x>0) for x in c)), sum(val[E[a,b]] for a,b in C(range(len(D)),2))
        x,e=test(pts); bad+=x>0; eqs+=e; pts[1],pts[2]=pts[2],pts[1]; badsw+=test(pts)[0]>0; N+=1
    print('sets',N,'equalities',eqs,'violating',bad,'after swap (control)',badsw)
    print('RESULT','ok' if bad==0 and badsw==N else 'FAILED'); sys.exit(0 if bad==0 and badsw==N else 1)
if __name__=='__main__': test() if sys.argv[1:]==['test'] else main()
