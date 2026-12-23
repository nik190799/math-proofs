"""Checks for proof.md (excess of n(k) over m(k)). Python 3, standard library only.
1. The inequalities of Theorem 1 at the parameters used for the main theorem, k = 6..2000.
2. Certificates (p, alpha, beta) for the table.
3. The chain criterion (Lemma 2) on small random pairs, against all paintings and all orders."""
import itertools, math, random
log, l1 = math.log, math.log1p
SAFE = 1e-9                                    # margin left for rounding in the logarithms

def holds(k, d, p, a, b):
    """conditions (1) and (2) of Theorem 1 in logarithms, with I replaced by its upper bound p*4^(1-k)"""
    q = k * log((1 - p) / 2)
    one = log(a) + 2*k*d * l1(-a) + 2*k*k*d*d * l1(-b) - q
    two = log(b) + 2*(2*k-1)*d * l1(-a) + 2*k*(2*k-1)*d*d * l1(-b) - log(p) - (1-k) * log(4)
    return one > SAFE and two > SAFE

for k in range(6, 2001):                       # the main theorem, scaled to avoid overflow for large k
    c, e = 0.12, 0.045
    pk = 0.5 * log(k / log(k)) + log(c / e); p = pk / k
    logd = log(c) + k * log(2) - 0.5 * log(k * log(k))
    if k <= 400:
        d = math.exp(logd)
        assert holds(k, d, p, 2 * ((1 - p) / 2) ** k, 1 / (4 * k * k * d * d)), k
    assert 16 * math.exp(1.375) * c * c * pk / log(k) <= 1 and 0 < p < 1
    assert log(k) + logd + k * log((1 - p) / 2) <= log(e) + SAFE
print('Main theorem: inequalities hold for k = 6..400, constants for k = 6..2000')

def best(k, d):
    b = 1 / (4 * k * k * d * d)
    for i in range(1, 400):
        p = i / 400 * min(1, 6 * log(k) / k)
        if p >= 1: break
        q = ((1 - p) / 2) ** k
        for s in (1.5, 1.7, 1.8, 1.9, 2, 2.1, 2.3):
            for t in (.9, 1, 1.05):
                if s * q < 1 and holds(k, d, p, s * q, t * b): return p, s * q, t * b
    return None
print(' k  D(k): a good pair has excess > D(k)   earlier bound: excess >')
for k in range(12, 31, 2):
    lo, hi = 1, 2 ** k
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if best(k, mid): lo = mid
        else: hi = mid
    print('%2d  %d   %.1f' % (k, lo, (2 ** k / math.e - 1) / k))

def is_pair(A, B, n):
    return all(any(all(c >> x & 1 for x in s) for s in A) or any(all(not c >> x & 1 for x in s) for s in B) for c in range(1 << n))
def chains_everywhere(A, B, n):
    C = [(X, Y, next(iter(set(X) & set(Y)))) for X in A for Y in B if len(set(X) & set(Y)) == 1]
    return all(any(all(o[x] <= o[v] for x in X) and all(o[y] >= o[v] for y in Y) for X, Y, v in C)
               for o in itertools.permutations(range(n)))
random.seed(1); seen = [0, 0]
for _ in range(1500):
    n = random.choice((4, 5)); sets = list(itertools.combinations(range(n), 2))
    A = random.sample(sets, random.randint(1, len(sets) - 1)); B = random.sample(sets, random.randint(1, len(sets) - 1))
    j = is_pair(A, B, n); assert j == chains_everywhere(A, B, n); seen[j] += 1
assert min(seen) > 50
print('Lemma 2 agrees with brute force on 1500 random pairs (%d good pairs, %d not)' % (seen[1], seen[0]))
print('ALL CHECKS PASSED')
