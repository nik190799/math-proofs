#!/usr/bin/env python3
"""Exact checks for the page proof-cycles-five-or-more-colours-2.md:
     M(k) <= 2k-3/2 for k >= 5,   M(k) <= 2k-3/2-1/sqrt(k) for k >= 49.
Fractions only; a square root is always replaced by a rational bound on the safe side.
  (no option)   Part 1 (arithmetic of the proof) and Part 2 (tests on random sets of types)
  --faults      every planted fault must be noticed
Exit code 0: all passed."""
import sys, random
from fractions import Fraction as F
from math import isqrt
N = 10**15
HALF = F(1, 2)

def lo(x):                      # rational lower bound of sqrt(x)
    x = F(x); return F(isqrt(x.numerator*N*N//x.denominator), N)
def up(x):
    r = lo(x)
    return r if r*r == x else r+F(1, N)
class Bad(Exception): pass
def need(c, name):
    if not c: raise Bad(name)

# ---------------------------------------------------------------- polynomials
def padd(a, b, t=1):
    n = max(len(a), len(b)); a = list(a)+[F(0)]*(n-len(a)); b = list(b)+[F(0)]*(n-len(b))
    return [x+t*y for x, y in zip(a, b)]
def pmul(a, b):
    r = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def positive_from(p, x0, name): # p(x0+t) has coefficients >= 0 and p(x0) > 0: so p > 0 on [x0,oo)
    r = [F(0)]
    for c in reversed(p): r = padd(pmul(r, [F(x0), F(1)]), [F(c)])
    need(r[0] > 0 and all(c >= 0 for c in r), name)

# ---------------------------------------------------------------- Part 1
def vbound(p, q, u):            # upper bound of v/w from the two means (p+q >= 1)
    return 2-p+u*(p+F(q, 2))-2*lo(u*(p+q-1))
def small(k, flt=None):         # Section 4, 5 <= k <= 19
    u = HALF; rho = F(3358, 10000); g = F(4142, 10000)
    if flt == 'rho': rho = F(33, 100)
    if flt == 'g': g = F(1, 2)
    for p in range(1, k+1):
        for q in range(0, k-p+1):
            b = vbound(p, q, u)
            if p == 1 and q == 1: need(b <= rho, 'half (1,1)')
            if p == 1 and q >= 2: need((F(3, 2)+F(q, 4))**2 <= 2*q, 'half (1,q)')
            if p >= 2: need(b <= -g, 'half p>=2')
    # 4.1  a type without a hub: number u and bound beta < 1/2 for all types that are not pure
    u1, beta = (F(7, 10), F(23, 60)) if k == 5 and flt != 'u5' else (HALF, rho)
    for p in range(1, k+1):
        for q in range(0, k-p+1):
            if (p, q) != (1, 0): need(vbound(p, q, u1) <= beta, '4.1 with a hub')
    for z, cap in ((0, F(3, 2)/(k-1)), (1, HALF/(k-2))):
        q = k-z
        need(cap**2 <= u1/(q-1), '4.1 cap')
        need(2+u1*F(q, 2)-u1/cap-(q-1)*cap <= beta, '4.1 without a hub')
    need((HALF-beta)*(2*k-F(3, 2)) > (1-beta)*F(3, 2), '4.1 end')
    # 4.2
    A = lambda m: F(3, 4)-(1-2*rho)*m           # bound of delta+g*W2
    need(A(3) < 0, 'm<=2')
    need(A(0)/g < k-F(3, 2), 'm=0')
    Y = k-HALF-A(1)/g
    need(Y > 1 and Y*(Y-1)/4 > A(1), 'm=1')
    need(F(5, 4)/rho > 3 and 2*A(2) < 1, 'm=2')
def large(flt=None):            # Section 5, all k >= 20 (first part) and all k >= 49 (second part)
    c58 = F(58, 100) if flt != 'c58' else F(30, 100)
    need(2*lo(F(4, 3)) >= F(5, 3)+F(6427, 10000), '-0.6427')
    need(2*lo(F(7, 3))-2-F(2, 3) >= F(388, 1000) and F(388, 1000)/F(4, 3) >= F(291, 1000)
         and F(291, 1000)*2 >= c58, 'c(z)')
    X = [F(0), F(1)]; C = lambda c: [F(c)]
    # first part; variable k
    k0 = 20 if flt != 'k0' else 6
    u = F(4, k0); f = F(3, 2); L = [F(-3, 4), F(1)]                     # L = k-3/4
    need(F(6427, 10000)-u >= F(98, 100)*up(u) and 2-2*up(u) >= F(98, 100) and u+F(98, 100)*up(u) < 1, 'g first')
    positive_from([F(-2), HALF], k0, 'z=1 first')                       # k-2 > k(1-e), e=1/2
    km = [F(-1), F(1)]
    # F0: (1.96)^2 (k-3/2)^2 > (19/4)^2 k
    positive_from(padd([c*F(196, 100)**2 for c in pmul([-f, F(1)], [-f, F(1)])], [F(0), F(19, 4)**2], -1), k0, 'F0 first')
    def f1(f, lead, x0, tag, var):  # lead, var: polynomials for the lower bound of eps*T and for k
        v1 = padd(var, C(1), -1)
        a = padd(pmul([6-f], pmul(var, v1)), padd(pmul([4*f], v1), pmul([2*f], pmul(var, var))), -1)
        positive_from(a, x0, 'F1 a<=f '+tag)
        positive_from(padd(pmul([2-f], v1), [f*f], -1), x0, 'F1 a>=2k-f '+tag)
        positive_from(padd(lead, C(10), -1), x0, 'eps T>10 '+tag)
        mid = padd(padd(lead, var, -1), C(4), -1)                        # lead-k-4
        mid = padd(mid, pmul([c58], padd(var, C(2*f), -1)))              # +0.58(k-2f)
        positive_from(padd(pmul(mid, v1), pmul([f], var), -1), x0, 'F1 middle '+tag)
    f1(f, L, k0, 'first', X)
    # second part; variable r = sqrt(k) >= 7
    r0 = 7 if flt != 'r0' else 5
    f = F(165, 100); u = F(4, r0*r0); K = [F(0), F(0), F(1)]
    need(2-HALF+F(1, r0) <= f, 'f second')
    need(F(6427, 10000)-u >= F(4, r0)-2*u and F(2, r0) < HALF and F(4, r0)-u < 1, 'g second')
    # k-2 > k(1-e), 1-e = 1/2+1/r <= 0.65
    positive_from([F(-2), F(0), F(35, 100)], r0, 'z=1 second')
    lead = [F(-3, 4), F(-2), F(1)]                                      # k-2r-3/4
    # F0: times r^2: (k-2r-3/4+1/r+1/k)-(k+4)+(4/r-8/k)(k-f) > 0
    p = [F(1), F(1), F(-3, 4)-4, F(-2)]
    p = padd(p, pmul([F(-8), F(4)], [-f, F(0), F(1)]))
    positive_from(p, r0, 'F0 second')
    f1(f, lead, r0, 'second', K)
def part1(flt=None):
    for k in range(5, 20): small(k, flt)
    if flt == 'k20': small(20)
    large(flt)

# ---------------------------------------------------------------- Part 2: types, exact vertices
# a type is a tuple of (label, 2*value), one entry for each colour
def meets(x, y): return sum(1 for a, b in zip(x, y) if a[0] == b[0] and a[1]+b[1] >= 2)
def vertex(types, k):           # simplex method in fractions, start at w=0, Bland's rule: ends at a vertex
    labs = sorted({(c, x[c][0]) for x in types for c in range(k) if x[c][1]})
    n = len(types); m = len(labs)
    rows = [[F(x[c][1], 2) if x[c][0] == l else F(0) for x in types]+[F(int(i == j)) for j in range(m)]+[F(1)]
            for i, (c, l) in enumerate(labs)]
    z = [F(-1)]*n+[F(0)]*(m+1); basis = [n+i for i in range(m)]
    while True:
        j = next((j for j in range(n+m) if z[j] < 0), None)
        if j is None: break
        _, _, i = min((r[-1]/r[j], basis[i], i) for i, r in enumerate(rows) if r[j] > 0)
        d = rows[i][j]; rows[i] = [a/d if a else a for a in rows[i]]; R = rows[i]
        nz = [(t, a) for t, a in enumerate(R) if a]
        for r in rows+[z]:
            if r is not R and r[j]:
                d = r[j]
                for t, a in nz: r[t] -= d*a
        basis[i] = j
    w = [F(0)]*n
    for i, b in enumerate(basis):
        if b < n: w[b] = rows[i][-1]
    return [(x, a) for x, a in zip(types, w) if a > 0]

def rand_type(rng, k, nl, style):
    lab = [0 if rng.random() < style['same'] else rng.randrange(nl) for _ in range(k)]
    s = rng.random(); val = [0]*k
    if s < style['none']:
        val = [1]*k
        if rng.random() < .4: val[rng.randrange(k)] = 0
    else:
        p = 1 if s < style['one'] else rng.randint(2, max(2, min(k, 4)))
        q = 0 if rng.random() < style['pure'] and p == 1 else rng.randint(1, max(1, int((k-p)*style['q'])))
        pos = rng.sample(range(k), min(k, p+q))
        for i, c in enumerate(pos): val[c] = 2 if i < p else 1
    return tuple(zip(lab, val))
def family(rng, k, size, misses, seed=()):
    st = dict(same=rng.choice([.2, .5, .7, .9]), none=rng.choice([0, 0, .1, .3]), one=rng.choice([.6, .8, 1]),
              pure=rng.choice([0, .1, .4]), q=rng.choice([.15, .35, .6, 1]))
    if rng.random() < .25: st.update(none=0, one=1, q=.01, pure=.3)   # many (1,1)-types
    nl = rng.choice([2, 2, 3, 4]); P = list(seed); seen = set(P)
    for _ in range(size*40):
        x = rand_type(rng, k, nl, st)
        bad = sum(1 for y in P if not meets(x, y))
        if x in seen or bad > misses: continue
        misses -= bad; P.append(x); seen.add(x)
        if len(P) >= size: break
    return P
def double(k):                  # two pure types in each colour, weight 1 each: T = 2k; only the k pairs of one colour do not meet
    return [tuple((i, 2) if d == c else ((i if c < d else 1-i), 0) for d in range(k)) for c in range(k) for i in (0, 1)]
def lines(k):                   # all lines of the affine plane of prime order k-1, all values 1/2
    n = k-1
    return [tuple([((a*x+y) % n, 1) for a in range(n)]+[(x, 1)]) for x in range(n) for y in range(n)]

def test(D, k, rng, cnt, flt=None):
    """D: list of (type, weight), a vertex. All inequalities carry the correction for pairs that do not meet;
       for a legal set this correction is 0."""
    n = len(D); X = [x for x, _ in D]; w = [a for _, a in D]; T = sum(w); eps = T-(2*k-2); R = range(n)
    P = [sum(1 for t in x if t[1] == 2) for x in X]; Q = [sum(1 for t in x if t[1] == 1) for x in X]
    M = [[meets(x, y) for y in X] for x in X]
    miss = lambda i, j: M[i][j] == 0
    lost = sum(w[i]*w[j] for i in R for j in R if miss(i, j))
    S = {}
    for i in R:
        for c in range(k):
            S.setdefault((c, X[i][c][0]), [F(0)]*3)[2-X[i][c][1]] += w[i]
    for (H, q, I) in S.values(): need(H+q/2 <= 1, 'load')
    full = sum(1 for H, q, I in S.values() if H+q/2 == 1)
    need(n <= full, 'vertex')
    Dd = sum(H*(2-H)+q*(2-2*H-q)+2*I*(1-H) for H, q, I in S.values())
    offd = sum(w[i]*w[j]*(M[i][j]-1) for i in R for j in R if i != j)
    need(T*(2*k-T) == Dd+sum(w[i]**2*(M[i][i]-1) for i in R)+offd, 'pair count')
    def v(i, u):
        a = 2-P[i] if flt != 'v' else F(3, 2)-P[i]
        return w[i]*a+u*(w[i]*(P[i]+F(Q[i], 2))-1)-w[i]**2*(P[i]+Q[i]-1)
    for u in (0, F(4, k), HALF, F(7, 10), 2):
        need(eps*T <= sum(v(i, u) for i in R)-offd, '(1)')
    cnt['V'] += 1
    Hub = lambda i, c: S[(c, X[i][c][0])][0]
    none = [i for i in R if P[i] == 0]; one = [i for i in R if P[i] == 1]
    hubc = {i: next(c for c in range(k) if X[i][c][1] == 2) for i in one}
    def onlab(i): return sum(Hub(i, c) for c in range(k))
    for i in none:
        H0 = sum(Hub(i, c) for c in range(k) if X[i][c][1] == 0)
        d = sum(w[j] for j in R if miss(i, j))
        need(T-d+(Q[i]-1)*w[i] <= 2*Q[i]-(onlab(i)-H0)+H0, 'row'); cnt['row'] += 1
    W0 = sum(w[i] for i in none)
    if none and one:
        B = max(onlab(i) for i in none)
        if flt == 'H4': B -= F(3, 2)
        for A in (one, [i for i in one if rng.random() < .5], [i for i in one if 3*Q[i] <= k-1]):
            need(W0*(sum(w[i] for i in A)-B) <= 2*sum(w[i]*Q[i] for i in A)
                 + sum(w[i]*w[j] for i in A for j in none if miss(i, j)), '(5)'); cnt['H4'] += 1
    legal = lost == 0
    lc = {}
    for i in one:
        if Q[i] == 0: lc.setdefault(hubc[i], set()).add(X[i][hubc[i]][0])
    if legal:
        for c, ls in lc.items():
            need(len(ls) == 1, 'pure label'); l = min(ls); cnt['pure'] += 1
            need(all(X[i][c][0] == l for i in none), 'pure/none')
            need(all(X[i][c][0] == l for i in one if hubc[i] == c), 'pure/one')
            for i in one:
                for j in one:
                    if hubc[i] == hubc[j] and hubc[i] not in lc and X[i][hubc[i]][0] != X[j][hubc[j]][0] \
                       and X[i][c] == X[j][c] and X[i][c][1] == 1: need(X[i][c][0] == l, '(6)'); cnt['P2'] += 1
        com = {}
        for c in range(k):
            E = [i for i in one if Q[i] == 1 and hubc[i] == c]
            if E: need(sum(w[i] for i in E) <= 2, '3.4'); cnt['O'] += 1
            if len({X[i][c][0] for i in E}) > 1:
                hs = {next((d, X[i][d][0]) for d in range(k) if X[i][d][1] == 1) for i in E}
                need(len(hs) == 1, '3.4 common half'); com[c] = min(hs)[0]; cnt['O2'] += 1
        need(not any(com.get(d) == c for c, d in com.items()), 'crossed classes')
        if not none and k <= 19:       # (8) and the pair count there
            sg = {c: sum(w[i] for i in one if hubc[i] == c) for c in range(k)}
            m = k-len(lc); W2 = sum(w[i] for i in R if P[i] >= 2)
            sig = sum(sg[c] for c in lc)
            W11 = sum(w[i] for i in one if Q[i] == 1 and hubc[i] not in lc)
            need(eps*T <= sig+F(3358, 10000)*W11-F(4142, 10000)*W2, '(8)'); cnt['star'] += 1
            for c in range(k):
                if c in lc or not sg[c]: continue
                need(sg[c]**2-sg[c] <= 4*(len(lc)-sig)+2*(m-1)*sg[c], 'pairs 4.2'); cnt['pairs'] += 1
    # (7) and 5.3 for two hub labels of one colour
    u = F(4, k)
    for c in range(k):
        ls = sorted({X[i][c][0] for i in one if hubc[i] == c})
        for l1 in ls:
            for l2 in ls:
                if l2 < l1: continue
                for thin in (0, 1):
                    S1 = [i for i in one if hubc[i] == c and X[i][c][0] == l1 and (not thin or 3*Q[i] <= k-1)]
                    S2 = [] if l1 == l2 else [i for i in one if hubc[i] == c and X[i][c][0] == l2 and (not thin or 3*Q[i] <= k-1)]
                    if not S1: continue
                    U = S1+S2
                    tot = sum(w[i]*w[j]*(M[i][j]-1) for i in U for j in U)
                    dd = sum(w[i]*w[j] for i in S1 for j in S2 if miss(i, j))
                    r = {i: F(rng.randint(0, 8), 8) for i in U}
                    a1, a2 = (sum(r[i]*w[i] for i in Z) for Z in (S1, S2))
                    fac = 2 if flt != 'G' else 4
                    need(tot+4*dd >= fac*a1*a2+sum((1-r[i]**2)*w[i]**2*Q[i] for i in U), '(7)'); cnt['G'] += 1
                    if thin:
                        A = sum(w[i] for i in U)
                        need(sum(v(i, u) for i in U)-(tot-sum(w[i]**2*Q[i] for i in U))-4*dd
                             <= min(A, 2-A)+u*A-F(291, 1000)*u*sum(w[i]*Q[i] for i in U), '5.3'); cnt['5.3'] += 1
    if k >= 20:                        # the total bound before the largeness of T is used
        A = [i for i in one if 3*Q[i] <= k-1]
        if all(len({X[i][c][0] for i in A if hubc[i] == c}) <= 2 for c in range(k)):
            a = sum(w[i] for i in A); g = F(98, 100)*lo(u)
            need(eps*T <= min(a, 2*k-a)+u*a-F(291, 1000)*u*sum(w[i]*Q[i] for i in A)+sum(v(i, u) for i in none)
                 - g*(T-a-W0)+2*lost, 'total'); cnt['total'] += 1
            if T > 2*k-F(3, 2): cnt['total, T>2k-3/2'] += 1
    if T > 2*k-2: cnt['T>2k-2'] += 1
    if legal: cnt['legal'] += 1; cnt['max(T-2k) legal'] = max(cnt.get('max(T-2k) legal', F(-99)), T-2*k)
def part2(rounds=1, flt=None, seed=1):
    from collections import Counter
    rng = random.Random(seed); cnt = Counter(); cnt['max(T-2k) legal'] = F(-99)
    for k in (6, 8):                   # affine planes: T = 2k-2
        test(vertex(lines(k), k), k, rng, cnt, flt)
    for k in range(5, 9):              # one pure type in each colour
        test([(tuple((0, 2 if d == c else 0) for d in range(k)), F(1)) for c in range(k)], k, rng, cnt, flt)
    for k, size, num in ((3, 9, 60), (4, 12, 80), (5, 14, 120), (6, 16, 120), (8, 16, 80), (12, 18, 40), (20, 20, 30), (24, 22, 15)):
        for i in range(num*rounds):
            for misses in (0, rng.randint(1, 12), 60):
                P = family(rng, k, size, misses)
                if P: test(vertex(P, k), k, rng, cnt, flt)
    for k, num in ((5, 60), (6, 60), (8, 40), (12, 20), (20, 25), (24, 15)):   # T > 2k-2, with a few pairs that do not meet
        for i in range(num*rounds):
            D = double(k); rng.shuffle(D); D = D[:len(D)-rng.randint(0, 2)]
            P = family(rng, k, len(D)+rng.randint(0, 4), rng.randint(0, 3*k), D)
            test(vertex(P, k), k, rng, cnt, flt)
    return cnt

if __name__ == '__main__':
    if '--faults' in sys.argv:
        ok = True
        for name in ('rho', 'g', 'u5', 'k20', 'c58', 'k0', 'r0'):
            try: part1(name); print('NOT NOTICED', name); ok = False
            except Bad as b: print('noticed  part 1', name, '->', b)
        for name in ('v', 'H4', 'G'):
            try: part2(1, name); print('NOT NOTICED', name); ok = False
            except Bad as b: print('noticed  part 2', name, '->', b)
        sys.exit(0 if ok else 1)
    try:
        part1(); print('Part 1: all arithmetic of the proof holds (k=5..19 one by one; k>=20 and k>=49 by polynomials)')
        c = part2(); print('Part 2: tests passed;', ', '.join(f'{a}: {b}' for a, b in c.items()))
    except Bad as b:
        print('FAILED:', b); sys.exit(1)
