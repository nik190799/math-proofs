# The 25 points 0, z^k, z^k(z-1), k = 0..11, z = exp(2 pi i/12): no five have ten different distances. Exact arithmetic in Z[z], z^4 = z^2 - 1.
from itertools import combinations
def mulz(v): a,b,c,d=v; return (-d,a,b+d,c)
Z=[(1,0,0,0)]
for _ in range(11): Z.append(mulz(Z[-1]))
def mul(u,v):
    r=[0]*4
    for x in u:
        r=[p+x*q for p,q in zip(r,v)]; v=mulz(v)
    return tuple(r)
def conj(v): return tuple(sum(v[i]*Z[-i%12][j] for i in range(4)) for j in range(4))
sub=lambda u,v:tuple(a-b for a,b in zip(u,v))
P=[(0,0,0,0)]+Z+[mul(z,sub(Z[1],Z[0])) for z in Z]
assert len(set(P))==25
d={}
for a,b in combinations(range(25),2): w=sub(P[a],P[b]); d[a,b]=mul(w,conj(w))
assert (0,0,0,0) not in d.values()
n=sum(1 for _ in combinations(range(25),5)); bad=sum(len({d[p] for p in combinations(s,2)})==10 for s in combinations(range(25),5))
print("points 25, different distances",len(set(d.values())),", five-point subsets",n,", with ten different distances",bad); assert bad==0
print("CLOSED: 25 points, no such five")
