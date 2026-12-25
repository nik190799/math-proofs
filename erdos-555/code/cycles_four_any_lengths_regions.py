# Exact check (integers only) of the regions of proof-cycles-four-any-lengths.md, Section 5. It tests that
# - the rays used by cycles_four_any_lengths_check.cpp generate the regions C1, C2, E, M1, M2;
# - the claim on these regions is at most the formula G of the theorem;
# - these five regions and M3 together cover all 0 <= k1 <= k2 <= k3 <= k4.
# Run: python3 cycles_four_any_lengths_regions.py
import itertools
from math import gcd
ORD=[(1,0,0,0),(-1,1,0,0),(0,-1,1,0),(0,0,-1,1)]
REG={'C1':[(-1,0,-1,1)],'C2':[(-2,-1,0,1)],'E':[(1,2,0,-2)],'M1':[(1,1,-1,0),(1,0,1,-1),(-1,-1,-1,2)],'M2':[(2,1,0,-1),(-1,-1,1,0)],'M3':[(1,1,1,-2),(-1,-2,0,2)]}
TAB={'C1':[(0,0,0,1),(0,0,1,1),(0,1,1,1),(1,1,1,2)],'C2':[(0,0,0,1),(0,0,1,1),(0,1,1,1),(1,1,1,3),(1,1,3,3)],'E':[(0,1,1,1),(1,1,1,1),(2,2,2,3),(2,2,3,3)],
 'M1':[(0,1,1,1),(1,1,1,2),(1,1,2,2),(1,1,2,3),(2,2,2,3)],'M2':[(0,1,1,1),(1,1,2,2),(1,1,2,3),(1,1,3,3)]}
FORM={'C1':(0,0,0,1),'C2':(0,0,0,1),'E':(1,1,0,0),'M1':(1,0,1,0),'M2':(2,1,0,0)}  # claim - S
A,B,MIN=(0,0,0,1),(1,1,0,0),[(1,0,1,0),(2,1,0,0),(0,-1,0,2)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def det3(m):return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
def rays(H): # pointed cone, every extreme ray is the null line of 3 independent tight rows
    R=set()
    for t in itertools.combinations(H,3):
        v=[(-1)**i*det3([[r[j] for j in range(4) if j!=i] for r in t]) for i in range(4)]
        if any(v):
            g=gcd(*v)
            for e in(1,-1):
                w=tuple(e*x//g for x in v)
                if all(dot(h,w)>=0 for h in H):R.add(w)
    return sorted(R)
G=lambda k:sum(k)+max(dot(A,k),dot(B,k),min(dot(m,k) for m in MIN))
for c in TAB:
    R=rays(ORD+REG[c]);assert R==sorted(TAB[c]),(c,R)
    f=FORM[c];assert all(sum(r)+dot(f,r)==G(r) for r in R)            # the claim is linear with these values at the rays
    assert f in (A,B) or f in MIN;                                     # f<=G is trivial for A,B; for f in MIN it must be the least one:
    if f in MIN: assert all(dot(f,r)<=dot(m,r) for r in R for m in MIN)
    # so claim <= G holds: claim = S+f, and f is A, B or the minimum
# cover: a point outside all regions violates one row of each
for ch in itertools.product(*REG.values()):
    H=ORD+[tuple(-x for x in h) for h in ch];R=rays(H)
    p=[sum(r[i] for r in R) for i in range(4)] if R else [0]*4        # a strictly violating point exists iff the sum of the rays is one
    assert not all(dot(h,p)<0 for h in ch),ch
print('regions ok: rays, claim <= G on C1 C2 E M1 M2; the six regions cover everything (M3 follows from E by hand)')
