# Lemma 15 (a): the 254 lines of ratios a:b:c. On each of them {0,+-a,+-b,+-c} is a type with one free ratio; exact bound for the points off the axis.
# Reads deglines.txt (symmetric.py) and lines205.txt.
TARGET=129      # |S| <= TARGET is to be proved
import os,sys,hashlib; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../five')
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
import sympy as sp
from math import gcd
from off_line import family,analyse
FIVE={(0,1,2,3,4,5,6),(0,2,3,4,5,6,8),(0,3,4,5,6,7,10),(0,2,4,5,6,8,10),(0,1,2,4,6,7,8)}   # treated by seven_circ.cpp and seven_join.py
def classes():       # one line per class: P is unchanged by permutations and sign changes of a,b,c
    a,b,d=sp.symbols('a b d'); need(hashlib.sha256(open('deglines.txt','rb').read()).hexdigest()=='3b9ef8c74c8a8c67bbe9797a4fa647779898abd0c1f063e8b001c97b9d32ae64','deglines.txt')
    S={l.strip() for l in open(HERE+'/lines205.txt')}; need(len(S)==205,'list of lines'); S|={l.strip() for l in open('deglines.txt')}; need(len(S)==254,'number of lines'); R=set()
    for l in S: f=sp.sympify(l); R.add(tuple(sorted(abs(int(f.coeff(x))) for x in(a,b,d))))
    R-={(0,0,1),(0,1,1)}; need(len(R)==22,'classes'); return sorted(R)      # those two classes are a=0 and a=b: points coincide
def points(c):       # the seven points as linear forms (u,v) = u+v*tau, twice as large as needed
    V=[]
    for v in sp.Matrix([list(c)]).nullspace(): m=sp.ilcm(*[x.q for x in v]); V.append([int(x*m) for x in v])
    return [(0,0)]+[(sg*2*V[0][i],sg*2*V[1][i]) for i in range(3) for sg in(1,-1)]
if __name__=='__main__':
    left=[]; top=0; tz=0
    for c in classes():
        P=points(c); zs,full,g,b,_,q=family(P); Z=set(zs); need(full==0,'common curves'); w=sorted(p[1] for p in P)      # w: the ratio tau = infinity
        if len(set(w))==7: h=gcd(*[x-w[0] for x in w]); Z.add(tuple((x-w[0])//h for x in w))
        n=max(q,2*(g+b[1])); r=[]
        for z in Z:
            fu,p=analyse(list(z)); r.append((7+20*sum(u[0]=='C' for u in fu)+7*sum(u[0]=='L' for u in fu)+2*len(p),z))
        need(all(x<=TARGET or z in FIVE for x,z in r),'set of integers')
        tz=max([tz]+[x for x,z in r if z not in FIVE]); print(c,'other points at non-special ratios <=',n,'; special sets of integers',len(Z),flush=True)
        if 7+n>TARGET: left.append(c)
        else: top=max(top,7+n)
    print('at non-special ratios at most',top,'points in all, except for the lines',left,'; special sets of integers at most',tz)
    open('lines_left.txt','w').write(repr(left)); need(left==[(1,1,1),(1,1,2)],'lines left for irrational.py'); need(top<=TARGET,'bound')
    print('CLOSED: 254 lines of ratios, without five sets of integers and the irrational ratios on the lines a+b=c and a+b=2c')
