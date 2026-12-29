# lines of ratios on which two distances of {0,+-a,+-b,+-c} agree (one per symmetry class): exact bound for the other points
import os,sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../five')
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
import sympy as sp
from math import gcd
from off_line import family,rat
from off_line import analyse
a,b,d=sp.symbols('a b d')
OLD=set()
OLD|=set(l.strip() for l in open(HERE+'/lines205.txt')); need(len(OLD)==205,'list of lines')
OLD|=set(l.strip() for l in open('deglines.txt'))
reps=set()
for l in OLD:
    f=sp.sympify(l); c=tuple(int(f.coeff(x)) for x in(a,b,d)); reps.add(tuple(sorted(map(abs,c))))
# the set {0,+-a,+-b,+-c} is unchanged by permutations and sign changes of a,b,c: one line per class is enough
reps-={(0,0,1),(0,1,1)}; reps=sorted(reps); # those two classes are a=0, a=b: points coincide
print("lines",len(OLD),"classes",len(reps),flush=True); BAD={}; TOP=0; COM=0
for c in reps:
    c=list(c); V=[]
    for v in sp.Matrix([c]).nullspace():
        m=sp.ilcm(*[x.q for x in v]); V.append([int(x*m) for x in v])
    P=[(0,0)]+[(sg*2*V[0][i],sg*2*V[1][i]) for i in range(3) for sg in(1,-1)]
    zs,full,g,bb=family(P); Z=set(zs); w=sorted(p[1] for p in P)
    if len(set(w))==7:
        q=0
        for x in w:q=gcd(q,x-w[0])
        Z.add(tuple((x-w[0])//q for x in w))
    r=sorted([(20*sum(u[0]=='C' for u in fu)+7*sum(u[0]=='L' for u in fu)+2*len(p),z) for z in Z if len(set(z))==7 for A in [analyse(list(z))] if A for fu,p in [A]],reverse=True)
    BAD.update({z:n for n,z in r if n>174}); g_=max(rat[-1],2*(g+bb[1])); TOP=max(TOP,g_)
    COM+=bool(full); print(c,"other points at non-special ratios <=",max(rat[-1],2*(g+bb[1])),"common curves",full,"special integer sets",len(Z),"largest",r[:7],flush=True)
print("DONE: non-special ratios on these lines: at most",TOP,"other points; integer sets with more than 174:",BAD)

need(len(OLD)==254 and len(reps)==22,'number of lines'); need(COM==0,'common curves'); need(TOP<=174,'non-special ratios')
need(set(BAD)<={(0,1,2,3,4,5,6),(0,2,3,4,5,6,8),(0,3,4,5,6,7,10),(0,2,4,5,6,8,10)},'integer sets'); print('CLOSED: 254 lines of ratios; the integer sets left are treated by seven_join.py and seven_circ.cpp')
