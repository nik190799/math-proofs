# Four collinear points with one parameter t. Family B: 0,t,2t,1 (0<t<1, t!=1/2). Family A: -1,-t,t,1 (0<t<1).
# z=(u,h), s=u^2+h^2. Atoms: linear alpha*s+beta*u=gamma, coefficients in Z[t].
import itertools, collections
from flint import fmpz_poly as Z, fmpq_poly as Q, fmpq
t=Z([0,1]); o=Z([1]); z0=Z([0])
FAM={'B':[z0,t,2*t,o],'A':[-o,-t,t,o]}
def atoms(P):
    """dict atom -> set of triples it serves; key ('x',i,j) axis, ('c',i,chord poly) chord"""
    T=[c for c in itertools.combinations(range(4),3)]
    ds=lambda i,j:(P[i]-P[j])**2
    need=[c for c in T if len({str(ds(i,j)) for i,j in itertools.combinations(c,2)})==3]
    A={}
    for k,c in enumerate(need):
        for i,j in itertools.combinations(c,2):
            e=(z0,2*(P[i]-P[j]),P[i]**2-P[j]**2)
            g=e[1].gcd(e[2]); m=(P[i]+P[j])          # u=(pi+pj)/2 : 2u=pi+pj
            A.setdefault(('x',str(m)),[(z0,2*o,m),set()])[1].add(k)
            for l in c:
                A.setdefault(('c',l,str(ds(i,j))),[(o,-2*P[l],ds(i,j)-P[l]**2),set()])[1].add(k)
    return need,A
def solve(a,b):
    """(U,Snum,D) with u=U/D, s=S/D"""
    D=a[0]*b[1]-a[1]*b[0]
    return (a[0]*b[2]-a[2]*b[0], a[2]*b[1]-a[1]*b[2], D)
def family(P):
    need,A=atoms(P); K=list(A); full=set(range(len(need)))
    curves=[k for k in K if A[k][1]>=full]
    names={}; spec=collections.defaultdict(list)
    def addsp(p):
        for f,_ in p.factor()[1]:
            if f.degree()>0: spec[str(f)]=[f]
    base={str(p) for p in P}
    for a,b in itertools.combinations(K,2):
        if a in curves or b in curves: continue
        U,S,D=solve(A[a][0],A[b][0])
        if D==0:                       # parallel: coincide only where gammas agree
            addsp(A[a][0][2]-A[b][0][2]); continue
        addsp(D)
        rest=full-A[a][1]-A[b][1]
        res={c:A[c][0][0]*S+A[c][0][1]*U-A[c][0][2]*D for c in K}
        if all(any(res[c]==0 for c in K if k in A[c][1]) for k in rest):
            g=U.gcd(S).gcd(D); q=(U//g,S//g,D//g)
            if D//g!=0 and q[2].leading_coefficient()<0: q=tuple(-v for v in q)
            names.setdefault(str(q),(q,set()))[1].update(c for c in K if res[c]==0)
        for c in K:
            if res[c]!=0: 
                addsp(res[c])
    return need,A,curves,list(names.values()),spec
if __name__=='__main__':
    for n,P in FAM.items():
        need,A,cu,N,sp=family(P)
        print(n,'triples',need,'atoms',len(A),'curves',cu,'names',len(N),'special polys',len(sp),'maxdeg',max(f.degree() for v in sp.values() for f in v))
        for q,_ in N: 
            U,S,D=q; H=S*D-U*U
            print('  u=(%s)/(%s) h2num=%s'%(U,D,H), 'ON' if H==0 else '')
