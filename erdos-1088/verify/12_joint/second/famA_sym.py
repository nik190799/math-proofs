# family A {-1,-t,t,1}: generic pair graph (all_parameters.py) + 4-set conditions {z1,z2,z3,p}, exact over Q(t). Finds every t where three different
# names of one generic clique can be tame together with each p; prints the factors.
import re,sys,pickle
src=open(''+__import__('os').environ.get('ALLPAR','../../4_four_on_line/second/all_parameters.py')+'').read()
src=src[:src.index("# at special f")].replace("fam=sys.argv[1]","fam='A'")
exec(src)
from collections import Counter
cl=list(nx.find_cliques(g)); print('generic clique sizes',Counter(map(len,cl)))
NG=nx.Graph(); NG.add_nodes_from(range(len(gen))); NG.add_edges_from(genE)
nc=list(nx.find_cliques(NG)); print('name cliques',Counter(map(len,nc)))
for c in nc:
    if len(c)>=3: print([tuple(str(v) for v in gen[x]) for x in c])
def nrm3(terms,Hs):
    """norm of R + sum of c_k*sqrt(M_k) with at most 2 radicals; polynomials"""
    R,rad=terms
    if not rad: return R
    if len(rad)==1: c,M=rad[0]; return R*R-c*c*M
    (c,M),(d,N)=rad                      # (R^2 - c^2M - d^2N)^2 - 4c^2d^2MN
    x=R*R-c*c*M-d*d*N; return x*x-4*c*c*d*d*M*N
def facs3(a,b,c,p):
    n=[gen[a],gen[b],gen[c]]; q=n[0][2]*n[1][2]*n[2][2]
    o=[n[1][2]*n[2][2],n[0][2]*n[2][2],n[0][2]*n[1][2]]
    L=[(d2(n[k],p)*o[k],[]) for k in range(3)]
    for k,(i,j) in enumerate(((0,1),(0,2),(1,2))):
        m=3-i-j; R=(n[i][1]*n[j][2]+n[j][1]*n[i][2]-2*n[i][0]*n[j][0])*n[m][2]
        M=(n[i][1]*n[i][2]-n[i][0]**2)*(n[j][1]*n[j][2]-n[j][0]**2)     # h_i h_j = +-sqrt(M)/(Di Dj)
        L.append((R,[(-2*n[m][2],M)]))
    o_=set()
    for x,y in itertools.combinations(range(6),2):
        R=L[x][0]-L[y][0]; rad=[r for r in L[x][1]]+[(-c_,M_) for c_,M_ in L[y][1]]
        v=nrm3((R,rad),None)
        if v==0: return None
        for f in facs(v):
            o_.add(str(f)); fobj[str(f)]=f
    return o_
ROOT=set(); bad=[]
for c in nc:
    for tri in itertools.combinations(c,3):
        S=None; gen_ok=True
        for p in range(4):
            s=facs3(*tri,p)
            if s is None: continue
            gen_ok=False; S=s if S is None else S&s
        if gen_ok: bad.append(tri)
        else: ROOT|={k for k in S if RR(fobj[k])}
print('triples of names never excluded generically',bad,'factors with a root where a triple survives',len(ROOT))
print('roots',sum(len(RR(fobj[k])) for k in ROOT)); 
R=sorted({(k,float(r)) for k in set(spec)|ROOT for r in RR(fobj[k])}); allf=set(fobj)
PAIR=[k for k in fobj if RR(fobj[k])]
pickle.dump((sorted(ROOT),),open('famA_root.pkl','wb'))
print(sorted((round(float(r),6),k[:60]) for k in ROOT for r in RR(fobj[k])))
