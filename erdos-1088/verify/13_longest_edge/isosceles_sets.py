# isosceles_sets.py: Lemma 31(c), exact, in Q(sqrt 5): every triple of S5, P5, P4 repeats a distance and has a circumradius smaller than the diameter. Any failure raises.
# S5 = square and centre, P5 = regular pentagon, P4 = four of its vertices and the centre.
from fractions import Fraction as Fr
from itertools import combinations
class R5:                                   # p + q sqrt5
    def __init__(s,p,q=0): s.p,s.q=Fr(p),Fr(q)
    def __add__(s,o): return R5(s.p+o.p,s.q+o.q)
    def __sub__(s,o): return R5(s.p-o.p,s.q-o.q)
    def __mul__(s,o): return R5(s.p*o.p+5*s.q*o.q,s.p*o.q+s.q*o.p)
    def __truediv__(s,o): n=o.p**2-5*o.q**2; return s*R5(o.p/n,-o.q/n)
    def sg(s):
        if s.p>=0 and s.q>=0: return int(s.p>0 or s.q>0)
        if s.p<=0 and s.q<=0: return -1
        t=s.p**2-5*s.q**2; return (1 if t>0 else -1)*(1 if s.p>0 else -1)
    def __eq__(s,o): return s.p==o.p and s.q==o.q
    def __lt__(s,o): return (s-o).sg()<0
    def __hash__(s): return hash((s.p,s.q))
# squared distances; circumradius 1 (O = centre)
sd=R5(Fr(5,2),Fr(-1,2)); dg=R5(Fr(5,2),Fr(1,2)); one=R5(1); two=R5(2); four=R5(4); O='O'
def pent(i,j): return one if O in (i,j) else (sd if (i-j)%5 in (1,4) else dg)
def sq(i,j): return one if O in (i,j) else (two if (i-j)%4 in (1,3) else four)
SH={'S5':([O,0,1,2,3],sq),'P5':([0,1,2,3,4],pent),'P4':([O,0,1,2,3],pent)}
def iso(x,y,z): return x==y or y==z or x==z
for n,(X,d) in SH.items():
    assert all(iso(d(p,q),d(q,r),d(p,r)) for p,q,r in combinations(X,3))
    D=max((d(p,q) for p,q in combinations(X,2)),key=lambda v:float(v.p)+float(v.q)*5**.5)
    for p,q,r in combinations(X,3):         # circumradius^2 < diam^2
        x,y,z=d(p,q),d(q,r),d(p,r); K=two*(x*y+y*z+z*x)-(x*x+y*y+z*z)
        if K.sg()==0: continue              # collinear: no circumcentre
        assert x*y*z/K < D*D/D
print('three points of S5, P5 or P4 have a circumradius smaller than the diameter of the set (or are collinear): OK')
