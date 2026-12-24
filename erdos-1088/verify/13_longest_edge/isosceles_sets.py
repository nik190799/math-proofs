# Exact checks, in Q and Q(sqrt 5), for the lemmas on isosceles sets and discs (longest edge). Prints OK lines; any failure raises.
# S5 = square and centre, P5 = regular pentagon, P4 = four of its vertices and the centre.
from fractions import Fraction as Fr
from itertools import combinations, permutations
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
# extensions of every 4-subset to a 5-set similar to S5, P5, P4; a fifth point is named by its squared distances to the 4 points
def rank_ok(d,Q): return any((two*(d(p,q)*d(q,r)+d(q,r)*d(p,r)+d(p,q)*d(p,r))-(d(p,q)*d(p,q)+d(q,r)*d(q,r)+d(p,r)*d(p,r))).sg()!=0 for p,q,r in combinations(Q,3))
mx=0
for n,(X,d) in SH.items():
    for om in X:
        A=[p for p in X if p!=om]; assert rank_ok(d,A); ext=set()
        for m,(Y,e) in SH.items():
            for t in permutations(Y,4):
                c=d(A[0],A[1])/e(t[0],t[1])
                if all(d(A[i],A[j])==c*e(t[i],t[j]) for i,j in combinations(range(4),2)):
                    z=[y for y in Y if y not in t][0]; ext.add(tuple(c*e(z,y) for y in t))
        mx=max(mx,len(ext))
assert mx==2; print('four points are in at most',mx,'sets similar to S5, P5, P4: OK')
# constants in the proofs, as inequalities between rational numbers
F=Fr; r=F(1,16)
assert F(11,16)>F(5,8)                                                       # scalene cluster: |ax| > |xy|
assert F(5,16)-F(1,8)==F(3,16)==F(1,8)+r                                     # sets X_b + q are isosceles
assert 1-F(3,16)==F(13,16)>=F(3,4) and 1-F(1,8)>F(3,16) and 1-2*F(1,8)==F(3,4)   # crowded end, first part
assert F(1,8)+F(3,16)==F(5,16) and r+F(3,16)==F(1,4)<F(5,16) and F(5,16)+r==F(3,8)==F(1,4)+F(1,8)
assert F(3,4)-F(5,16)==F(7,16)>F(3,8)                                        # crowded end, second part
ra=F(9,16); xlo=(ra-1+1)/2; xhi=(1-ra+1)/2; assert (xlo,xhi)==(F(9,32),F(23,32))
ylo2=ra-F(1,4); yhi2=F(3,4); assert ylo2==F(5,16) and 4*ylo2>1
assert F(559,1000)**2<ylo2 and F(8661,10000)**2>yhi2
assert (xhi-xlo)**2+(F(8661,10000)-F(559,1000))**2 < F(54,100)**2 and F(54,100)<F(3,4)-F(1,8)   # both ends crowded
assert F(9,16)>F(1,3) and F(15,16)**2>F(1,3)                                 # points near a or b, crowded end: no two small radii
assert F(1,2)>9*F(4,100) and F(1,2)==9*F(1,18) and F(555,10000)<F(1,18)      # disc lemma, for U and for the discs of the program
assert F(1,2)+F(4,100)==F(54,100)<F(15,16) and F(1,2)-F(4,100)>F(1,8)        # radii of the points of U
print('constants OK')
