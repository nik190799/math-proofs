"""Checks for proof.md: the table of Corollary 2 and Theorem 5 for small k (exact integers),
and, in floating point, Theorem 4 on random small graphs with the family of all minimal vertex covers. Python 3, standard library only."""
import itertools, random
from fractions import Fraction

def upper(b):
    return min(2**k + sum((b//k + (i < b % k))**2 for i in range(k)) for k in range(1, b+1))

def lower(b, U):
    """min over M < U of M + least N with N^M >= 2^(b^2), or U if this is larger"""
    best, T = U, 1 << (b*b)
    for M in range(1, U):
        lo, hi = 1, best - M          # only N < best - M can improve
        if hi <= 1 or (hi-1)**M < T: continue
        while lo < hi:
            mid = (lo+hi)//2
            if mid**M >= T: hi = mid
            else: lo = mid+1
        best = min(best, M+lo)
    return best

table = {1:3,2:6,3:9,4:12,6:20,7:25,8:30,9:35,12:52,13:59,16:80,20:112,24:148,25:157,36:280,41:345,42:358}
found = {}
for b in range(1, 61):
    U = upper(b)
    if lower(b, U) == U: found[b] = U
assert found == table, found
print("table of Corollary 2: OK")

for k in range(2, 9):
    # t = nearest integer to sqrt(2^k ln 2): (t-1/2)^2 < 2^k ln 2 < (t+1/2)^2
    L = Fraction(693147180559945, 10**15)
    t = next(t for t in range(1, 10**4) if (Fraction(2*t+1, 2))**2 > 2**k*L)
    U = 2**k + k*t*t
    assert lower(k*t, U) == U and upper(k*t) == U
print("Theorem 5 for k = 2..8: OK")

random.seed(1); jams = 0; least = 9.0
while jams < 2000:
    n = random.randint(2, 6)
    E = [e for e in itertools.combinations(range(n), 2) if random.random() < random.choice((.3, .5, .8))]
    if not E: continue
    cover = [s for s in range(1 << n) if all(s >> u & 1 or s >> v & 1 for u, v in E)]
    cs = set(cover)
    R = [s for s in cover if not any(s >> i & 1 and s ^ (1 << i) in cs for i in range(n))]
    for _ in range(5):
        w = [random.choice((0, .25, .5, .75, 1, 1.25)) for _ in range(n)]
        Q = sum(w[u]*w[v] for u, v in E)
        F = 2**Q*sum(4**-sum(w[i] for i in range(n) if s >> i & 1) for s in R)
        least = min(least, F); assert F > 1-1e-12, (E, w, F)
    jams += 1
print("Theorem 4 on", jams, "random jams: OK, least value", round(least, 6))
print("ALL CHECKS PASSED")
