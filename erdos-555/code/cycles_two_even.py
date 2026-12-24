#!/usr/bin/env python3
"""Checks for the page proof-cycles-two-even.md (standard library only).

    python3 cycles_two_even.py            run all checks (exit 0 if all pass)
    python3 cycles_two_even.py --fault X  plant fault X; the run must fail (exit 1)
    python3 cycles_two_even.py --faults   plant every fault in turn; exit 0 only if
                                          each one is caught by the check it aims at

The program tests numbers and small cases. It is not part of the proof.
"""
import itertools
import random
import sys
import time
from fractions import Fraction as Fr

FAULT = None
FAULTS = {  # fault -> check that has to catch it
    'cap': 'local', 'gamma': 'local', 'square': 'split', 'half': 'split',
    'root': 'reduction', 'load': 'reduction', 'bound': 'search', 'lambda': 'search',
    'threshold': 'cases', 'right': 'cases', 'loss': 'cases', 'swap': 'cases',
    'hidden': 'blobs', 'sixth': 'blobs', 'one': 'blobs', 'rho': 'constants', 'eta': 'constants',
    'theta': 'vectors', 'extra': 'lower', 'clique': 'lower',
}
HALF = Fr(1, 2)
MUS = [Fr(1, 100), Fr(1, 10), Fr(1, 4), Fr(1, 2), Fr(2, 3), Fr(9, 10), Fr(1)]


class Failure(Exception):
    pass


def need(ok, text):
    if not ok:
        raise Failure(text)


def sqpos(c):
    return c * c if c > 0 else 0 * c


# ------------------------------------------------ Lemma 2: (7), (8), (9)
def psi(mu, xw, edges):
    """(7): xw = entry of the point, edges = entries of the edges at the point."""
    S = sum(edges, Fr(0))
    return ((3 + 2 * mu) * xw - xw * xw - 2 * xw * S + (2 + mu) * S - S * S
            + HALF * sum((z * z for z in edges), Fr(0)))


def local():
    rng = random.Random(1)
    n = 0
    least = None

    def check(mu, y, edges):
        nonlocal n, least
        lam, S = 2 + mu, sum(edges, Fr(0))
        gam = (5 + 2 * mu) / 4 + (Fr(1, 3) if FAULT == 'gamma' else 0)
        b = 2 * y + S
        p = psi(mu, y, edges)
        need(p <= y * y - y + lam * b - b * b / 2, '(8)')
        need(len(edges) != 1 or p == y * y - y + lam * b - b * b / 2, '(8), one edge')
        gap = lam * lam / 2 - p - sqpos(gam - b)
        need(isinstance(gap, Fr) and gap >= 0,
             '(9) fails: mu=%s point=%s edges=%s' % (mu, y, edges))
        least = gap if least is None else min(least, gap)
        n += 1

    top = Fr(5, 4) if FAULT == 'cap' else Fr(1)
    for mu in MUS:
        for i in range(17):
            for j in range(0, 81):
                for k in (1, 2, 3):
                    check(mu, top * Fr(i, 16), [Fr(j, 16) / k] * k)
        for y in (Fr(0), top):                  # the places where (9) is tight or nearly
            check(mu, y, [max(Fr(0), 2 + mu - 2 * y)])
            check(mu, y, [max(Fr(0), (5 + 2 * mu) / 4 - 2 * y)])
        for _ in range(3000):
            check(mu, top * Fr(rng.randrange(101), 100),
                  [Fr(rng.randrange(400), 100) for _ in range(rng.randrange(6))])
    # Identities: polynomials of degree <= 2 in every variable, so equality on a grid
    # with 3 values per variable proves them.
    V = (Fr(0), Fr(1), Fr(3))
    for mu, y, S in itertools.product(V, repeat=3):
        lam, gam, b = 2 + mu, (5 + 2 * mu) / 4, 2 * y + S
        need((3 + 2 * mu) * y - y * y - 2 * y * S + lam * S - S * S / 2
             == y * y - y + lam * b - b * b / 2, 'identity in (8)')
        need(lam * S - S * S / 2 + (gam - S) ** 2 == gam ** 2 + (S * S - S) / 2, 'square')
        need(lam ** 2 / 2 - gam ** 2 - (gam ** 2 - gam) / 2 == (2 * lam - 1) ** 2 / 32, 'gap')
        need(2 * gam == lam + HALF and gam > 1, 'gamma')
    if FAULT is None:
        need(least == 0, '(9) should be attained')
    return '%d exact cases of (8), (9); least margin %s' % (n, least)


# ------------------------------------------------ words
class Words:
    def __init__(self, r):
        self.r = r
        self.cube = list(itertools.product((0, 1), repeat=r))
        self.words = list(itertools.product((0, 1, 2), repeat=r))   # 2 is the star
        self.w = [t.count(2) for t in self.words]
        self.Q = [frozenset(q for q in self.cube
                            if all(u in (2, v) for u, v in zip(t, q))) for t in self.words]
        k = len(self.words)
        self.adj = [[j for j in range(k) if self.Q[i] & self.Q[j]] for i in range(k)]
        for i in range(k):
            for j in range(k):
                apart = any({a, b} == {0, 1} for a, b in zip(self.words[i], self.words[j]))
                need((j in self.adj[i]) != apart, 'the relation of words')

    def B(self, x):
        return sum(x[i] * sum(x[j] for j in self.adj[i]) for i in range(len(x)) if x[i])

    def F(self, x, mu, th=1):
        return self.B(x) - sum((1 + mu + th * w) * v for w, v in zip(self.w, x))

    def H(self, x, mu):
        return sum((3 + 2 * mu + w) * v for w, v in zip(self.w, x)) - self.B(x)


def random_vector(W, rng, D, disjoint):
    x = [Fr(0)] * len(W.words)
    used = set()
    for i in rng.sample(range(len(x)), len(x)):
        if not W.Q[i] <= D or rng.random() < .3:
            continue
        if W.w[i] == 0:
            x[i] = Fr(rng.randrange(21), 20)
        elif W.w[i] == 1:
            x[i] = Fr(rng.randrange(50), 20)
        elif not disjoint or not W.Q[i] & used:
            used |= W.Q[i]
            x[i] = Fr(rng.randrange(1, 80), 20)
    return x


def split():
    """(7) and the terms of the big words; Step 0."""
    rng = random.Random(2)
    n = steps = 0
    for r in (0, 1, 2, 3, 4):
        W = Words(r)
        for _ in range(300 if r < 4 else 40):
            mu = rng.choice(MUS)
            D = frozenset(q for q in W.cube if rng.random() < .85)
            x = random_vector(W, rng, D, True)
            tot = Fr(0)
            for w in D:
                i = W.words.index(w)
                ed = [x[e] for e in W.adj[i] if W.w[e] == 1 and x[e]]
                tot += psi(mu, x[i], ed) + (sum(ed) / 7 if FAULT == 'half' else 0)
            for s in range(len(x)):
                if W.w[s] > 1 and x[s]:
                    h = sum(x[i] for i in W.adj[s] if W.w[i] <= 1)
                    loads = sum(x[i] for i in W.adj[s] if W.w[i] == 0) + sum(
                        x[i] * len(W.Q[i] & W.Q[s]) / 2 for i in W.adj[s] if W.w[i] == 1)
                    need(h >= loads, 'h(sigma)')
                    tot += ((3 + 2 * mu + W.w[s]) * x[s] - x[s] ** 2 - 2 * x[s] * h
                            + (x[s] ** 2 if FAULT == 'square' else 0))
            need(tot == W.H(x, mu), 'splitting of H, r=%d' % r)
            n += 1
            x = random_vector(W, rng, D, False)      # Step 0
            while True:
                pair = [(i, j) for i in range(len(x)) for j in W.adj[i]
                        if i < j and W.w[i] > 1 and W.w[j] > 1 and x[i] and x[j]]
                if not pair:
                    break
                i, j = rng.choice(pair)
                ends = []
                for a, b in ((i, j), (j, i)):
                    y = list(x)
                    y[a], y[b] = x[i] + x[j], Fr(0)
                    ends.append((W.H(y, mu), y))
                f = x[i] / (x[i] + x[j])
                need(W.H(x, mu) == f * ends[0][0] + (1 - f) * ends[1][0], 'affine')
                x = max(ends, key=lambda t: t[0])[1]
                steps += 1
    return '%d vectors, %d moves of weight' % (n, steps)


def reduction():
    """Step 2: one big word against the loads b_w/2 of the points in its cube."""
    rng = random.Random(3)
    n = 0
    for mu in MUS:
        gam = (5 + 2 * mu) / 4
        for w in range(2, 60):
            c = 3 + 2 * mu + w
            up = gam * (Fr(9, 10) if FAULT == 'root' else 1)
            need(c * c <= up * up * 4 * 2 ** w, 'coefficient, weight %d' % w)
            need(w > 2 or c == 4 * gam, 'equality for weight 2')
        for w in (2, 3, 4):
            for _ in range(400):
                k = 2 ** w
                b = [Fr(rng.randrange(30), 10) * rng.choice((0, 1, 1)) / rng.choice((1, 4))
                     for _ in range(k)]
                if rng.random() < .3:
                    b = [b[0]] * k
                h = sum(b) / 2
                xs = Fr(rng.randrange(100), 10)
                left = (3 + 2 * mu + w) * xs - xs * xs - 2 * xs * h
                best = sqpos((3 + 2 * mu + w) / 2 - h)
                fac = Fr(3, 2) if FAULT == 'load' else 1
                need(left <= best <= sum(sqpos(gam - fac * v) for v in b), 'reduction')
                n += 1
    return 'weights 2 to 59; %d random cubes' % n


def search():
    """Coordinate ascent for H - (lambda^2/2)|D| under the assumptions of Lemma 2."""
    rng = random.Random(4)
    best = None
    runs = 0
    fac = Fr(49, 50) if FAULT == 'bound' else 1
    for r, reps in ((0, 5), (1, 120), (2, 120), (3, 20)):
        W = Words(r)
        for rep in range(reps):
            mu = rng.choice(MUS)
            lam = 2 + mu
            D = frozenset(q for q in W.cube if rng.random() < .8 or rep % 2)
            x = random_vector(W, rng, D, False)
            idx = [i for i in range(len(x)) if W.Q[i] <= D]
            old = None
            for _ in range(12):
                rng.shuffle(idx)
                for i in idx:
                    c = 3 + 2 * mu + W.w[i] - 2 * sum(x[j] for j in W.adj[i] if j != i)
                    v = max(Fr(0), c / 2)
                    v = Fr(round(v * 5040), 5040)
                    x[i] = min(v, Fr(1)) if W.w[i] == 0 else v
                val = W.H(x, mu)
                if val == old:
                    break
                old = val
            gap = lam ** 2 / 2 * len(D) * fac - W.H(x, mu)
            need(gap >= 0, 'Lemma 2 fails, r=%d mu=%s x=%s' % (r, mu, x))
            lam2 = lam + (Fr(1, 9) if FAULT == 'lambda' else 0)
            need(lam2 * sum(x) == W.H(x, mu) + W.F(x, mu), 'lambda|x| = H+F')
            if D:
                best = gap if best is None else min(best, gap)
            runs += 1
    if FAULT is None:
        need(best < Fr(1, 10 ** 6), 'the search should reach equality')
    return '%d runs, least margin %s' % (runs, best)


# ------------------------------------------------ Section 3.4, step (d)
def offs(top, g, ka):
    """The grid, and with a loss also the grid shifted by 5 and 10 losses."""
    return [v + d * ka for v in range(0, top + 1, g) for d in ((0, 5, 10) if ka else (0,))]


def cases():
    """All covers on a grid of step 1/4 (t_1, t_half, t_0, u_1, u_half, q), all integers in
    units 1/400 so that a loss kappa can be 0 or 1/400, 1/100."""
    n = [0, 0, 0]
    U = 400
    g = U // 4
    for mu4 in (1, 2, 3, 4):
        for ca, cb in ((U, mu4 * g), (mu4 * g, U)):
            for ka in (0, 1, 4):
                # half-integral covers with (t_1+u_1)+(t_half+u_half)/2 <= c_a + kappa
                lim = ca + ka
                for t1 in sorted({*range(0, lim + 1, g), lim}):
                    for u1 in sorted({*range(0, lim - t1 + 1, g), lim - t1}):
                        rest = 2 * (lim - t1 - u1)
                        for th in range(0, rest + 1, g):
                            for uh in range(0, rest - th + 1, g):
                                for t0, q in itertools.product(offs(2 * U, g, ka),
                                                               offs(3 * U, g, ka)):
                                    first = min(th, q)
                                    two = t0 + abs(th - q) + uh
                                    small = 2 * t0 <= two
                                    # the sum of the two minima, twice
                                    nu2 = 2 * first + (2 * t0 if small else two)
                                    if FAULT == 'swap':
                                        nu2 = 2 * first + min(t0, two)
                                    if nu2 > 2 * (cb + 5 * ka):
                                        continue
                                    T = t1 + th + t0
                                    A = u1 + uh + q
                                    tot = 2 * U + mu4 * g     # 2 + mu
                                    los = 0 if FAULT == 'loss' and ka else ka
                                    if small and q >= th:
                                        n[0] += 1
                                        need(T <= U + mu4 * g + 6 * los, 'case 1')
                                    elif small:
                                        n[1] += 1
                                        need(T + A <= 2 * ca + cb + 7 * los, 'case 2')
                                    else:
                                        n[2] += 1
                                        need(T + A <= ca + 2 * cb + 11 * los, 'case 3')
                                    lo = U + mu4 * g - (g if FAULT == 'threshold' else 0)
                                    hi = tot - (g if FAULT == 'right' else 0)
                                    need(T <= lo + 6 * los or T + A <= hi + 11 * los,
                                         'conclusion of (J)')
    return 'covers in the three cases: %d, %d, %d' % tuple(n)


# ------------------------------------------------ (6) and (J) on small graphs
def cover(k, edges, loops):
    """Smallest half-integral fractional cover; loops need f*(A) >= 1/2.
    Values doubled. Returns (sum, cover)."""
    best = None
    nb = [[j for i, j in edges if i == v] for v in range(k)]   # smaller neighbours

    def go(v, f, tot):
        nonlocal best
        if best and tot >= best[0]:
            return
        if v == k:
            best = (tot, f[:])
            return
        lo = 1 if loops[v] else 0
        for j in nb[v]:
            lo = max(lo, 2 - f[j])
        for a in range(lo, 3):
            f.append(a)
            go(v + 1, f, tot + a)
            f.pop()
    go(0, [], 0)
    return best


def comps(k, edges):
    lab = list(range(k))
    for i, j in edges:
        a, b = lab[i], lab[j]
        if a != b:
            lab = [a if z == b else z for z in lab]
    return [[v for v in range(k) if lab[v] == c] for c in sorted(set(lab))]


def best_nu(k, edges, loops):
    out = []
    for c in comps(k, edges):
        pos = {v: i for i, v in enumerate(c)}
        ed = [(pos[i], pos[j]) for i, j in edges if i in pos]
        s, f = cover(len(c), ed, [loops[v] for v in c])
        out.append((s, c, f))                    # s = twice the matching value
    return out


def blobs():
    """Points of T and U stand for sets of measure 1; inside a point of T all pairs have one
    colour (a loop). Then (6) and (J) must hold without any loss."""
    rng = random.Random(5)
    n = tight = 0
    jobs = []
    for t, u in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 0), (3, 1)):
        m = t + t * (t - 1) // 2 + t * u
        jobs += [(t, u, c) for c in range(2 ** m)]
    for t, u in ((3, 2), (3, 3), (4, 1), (4, 2), (5, 1), (4, 3)):
        m = t + t * (t - 1) // 2 + t * u
        jobs += [(t, u, rng.getrandbits(m) if rng.random() < .5 else
                  sum((rng.random() < .8) << i for i in range(m))) for _ in range(500)]
        for _ in range(500):                    # structured colourings
            typ = [rng.randrange(3) for _ in range(t + u)]
            tab = {(a, b): rng.randrange(2) for a in range(3) for b in range(a, 3)}
            pr = [(i, i) for i in range(t)] + [(i, j) for i in range(t + u)
                                               for j in range(min(i, t))]
            jobs.append((t, u, sum(tab[tuple(sorted((typ[i], typ[j])))] << b
                                   for b, (i, j) in enumerate(pr))))
    for t, u, code in jobs:
        k = t + u
        pairs = [(i, j) for i in range(k) for j in range(min(i, t))]
        loops = [[False] * k, [False] * k]
        edges = [[], []]
        for i in range(t):
            loops[code >> i & 1][i] = True
        for b, e in enumerate(pairs):
            edges[code >> (t + b) & 1].append(e)
        res = [best_nu(k, edges[c], loops[c]) for c in (0, 1)]
        top = [max(s for s, _, _ in res[c]) for c in (0, 1)]    # doubled
        lo, hi = min(top), max(top)
        if FAULT == 'hidden':                   # forget that the matching is connected in U
            lo, hi = lo, hi - 1
        # (J) with the capacities lo/2 and hi/2
        ok = 2 * t <= lo + hi or 2 * (t + u) <= 2 * hi + lo
        need(ok, '(J) fails: %s' % ((t, u, code, top),))
        tight += 2 * t > lo + hi and 2 * (t + u) == 2 * hi + lo
        one = False
        for al in (0, 1):
            for s, c, f in res[al]:
                if not set(range(t)) <= set(c):
                    continue
                one = True
                pos = {v: f[i] for i, v in enumerate(c)}
                th = sum(pos[v] == 1 for v in range(t))
                t0 = sum(pos[v] == 0 for v in range(t))
                uh = sum(pos.get(v) == 1 for v in range(t, k))
                q = sum(pos.get(v, 0) == 0 for v in range(t, k))
                right = 2 * min(th, q) + min(2 * t0, t0 + abs(th - q) + uh)
                if FAULT == 'sixth':
                    right += 1
                need(top[1 - al] >= right, '(6) fails: %s' % ((t, u, code),))
        if FAULT == 'one':
            one = one and any(len(c) == k for _, c, _ in res[0])
        need(one, 'one colour connects T: %s' % ((t, u, code),))
        n += 1
    need(tight > 0, 'no tight case for (J)')
    return '%d coloured graphs, %d of them with equality in (J)' % (n, tight)


# ------------------------------------------------ constants in Sections 3 and 5
def constants():
    for r in range(0, 40):
        R = r + 2
        Phi = 2 ** (r + 2)
        for eta in (Fr(1), Fr(1, 10), Fr(1, 10 ** 6)):
            # sqrt(zeta) = z, the largest value allowed by both conditions
            z = min(Fr(1, 20 * R), eta / (32 * Phi))
            zeta = z * z
            Del = Fr(1, 2 * r + 4)
            chi = 2 * zeta / (Del - zeta)
            kap = 4 * Phi * z
            rho = min(Fr(1, 250), zeta / (5 * r + 11), eta / ((3 * r + 8) * Phi ** 2))
            if FAULT == 'rho':
                rho = eta / Phi ** 2
            need(zeta <= Del / 2 and chi <= 4 * zeta / Del == 8 * R * zeta <= Fr(1, 50), 'chi')
            need(kap <= eta / 8 and kap / 4 <= Fr(1, 32), 'kappa')
            need((r + Fr(5, 2)) * rho * Phi ** 2 <= eta / 3, 'loss in (F)')
            need((2 * r + 5) * rho / Fr(46, 100) <= (5 * r + 11) * rho <= zeta, 'good pairs')
            need((1 - zeta) * Fr(31, 32) >= Fr(96, 100) and Fr(96, 100) ** 2 / 2 >= Fr(46, 100),
                 'clusters')
            need(4 * z + zeta - z <= 4 * z and 3 * z * Phi <= kap, '(R1), (R2)')
            need(80 * R * zeta * Phi <= kap, '(R4)')
            need(8 * kap <= eta and 6 * kap < 1, 'loss in (J)')
        for eps in (Fr(1), Fr(1, 7), Fr(1, 1000)):
            eta = eps / ((2 if FAULT == 'eta' else 8) * Phi)
            need(3 * 2 ** r + 1 <= Phi and 1 + 2 * eta <= 2, 'Phi')
            need(2 * eta * Phi + 2 * eta <= 3 * eta * Phi == Fr(3, 8) * eps < eps / 2, 'end')
    return 'r = 0 to 39'


# ------------------------------------------------ vectors
def satisfies(W, x, mu, th=1):
    k = len(x)
    for m in range(1, 2 ** k):
        if W.F([x[i] if m >> i & 1 else Fr(0) for i in range(k)], mu, th) > 0:
            return False
    return holdsJ(W, x, mu)


def holdsJ(W, x, mu):
    return all(W.w[i] or x[i] <= (1 + mu) / 2 or sum(x[j] for j in W.adj[i]) <= 1 + mu / 2
               for i in range(len(x)))


def vectors():
    W1, W2 = Words(1), Words(2)                    # words of W1: 0, 1, star
    for mu in MUS:
        for W in (W1, W2):
            x = [1 + mu / 2 if w == 0 else Fr(0) for w in W.w]
            need(satisfies(W, x, mu) and sum(x) == 2 ** W.r * (1 + mu / 2), 'point vector')
        x = [Fr(0), Fr(0), 2 + mu]
        need(satisfies(W1, x, mu) and W1.F(x, mu) == 0, 'edge vector')
    x = [Fr(3, 2), Fr(3, 2), Fr(43, 100)]
    need(all(W1.F([x[i] if m >> i & 1 else Fr(0) for i in range(3)], Fr(1)) <= 0
             for m in range(1, 8)) and not holdsJ(W1, x, Fr(1)) and sum(x) > 3, 'without (J)')
    for th in (Fr(101, 100), Fr(21, 20), Fr(11, 10)):
        if FAULT == 'theta':
            th = Fr(1)
        lo, hi = Fr(0), Fr(3)                      # root of z^2 + (2-th) z = 2, from below
        for _ in range(40):
            z = (lo + hi) / 2
            lo, hi = (z, hi) if z * z + (2 - th) * z <= 2 else (lo, z)
        x = [Fr(1), Fr(1), lo]
        need(satisfies(W1, x, Fr(1), th) and sum(x) > 3, 'odd cycles longer than n')
    for n in range(2, 60):                         # known values, r = 0 and r = 1
        for m in range(2, n + 1):
            need(2 * n + m - 2 + 1 == 2 * n + m - 1
                 and 2 * (2 * n + m - 2) + 1 == 2 * (2 * n) + 2 * m - 3, 'known exact values')
            for a3 in range(1, 2 * n + 1):         # Figaj-Luczak with a_i n -> lengths
                need(2 * max(4 * n + 2 * m, 2 * n + 4 * m, n + m + a3) == 2 * 2 * (2 * n + m),
                     'known asymptotic value')
            for l in range(1, 3 * n):
                need((2 * l + n + m - 2 > 2 * (2 * n + m - 2)) == (2 * l > 3 * n + m - 2),
                     'border for long odd cycles')
    return 'extremal vectors, the vectors of Section 6, known values'


# ------------------------------------------------ constructions of Section 1
def has_cycle(adj, q):
    """Is there a cycle with exactly q edges? adj: list of bit masks."""
    def go(first, v, used, left):
        if left == 0:
            return bool(adj[v] >> first & 1)
        c = adj[v] & ~used
        while c:
            b = c & -c
            c ^= b
            if go(first, b.bit_length() - 1, used | b, left - 1):
                return True
        return False
    return any(go(s, s, (2 << s) - 1, q - 1) for s in range(len(adj)))


def mono_cycle(col, c, q):
    """has_cycle in colour c, component by component; bipartite ones skipped for odd q."""
    k = len(col)
    seen = set()
    for s in range(k):
        if s in seen:
            continue
        side, todo, odd = {s: 0}, [s], False
        while todo:
            v = todo.pop()
            for w in range(k):
                if w != v and col[v][w] == c:
                    if w not in side:
                        side[w] = 1 - side[v]
                        todo.append(w)
                    odd = odd or side[w] == side[v]
        seen |= set(side)
        pts = sorted(side)
        if len(pts) < q or (q % 2 and not odd):
            continue
        if has_cycle([sum(1 << i for i, w in enumerate(pts) if w != v and col[v][w] == c)
                      for v in pts], q):
            return True
    return False


def layers(sizes, cols):
    """Sets of the given sizes; an edge gets the colour of the later one of its two sets."""
    lab = [i for i, s in enumerate(sizes) for _ in range(s)]
    return [[cols[max(a, b)] for b in lab] for a in lab]


def product(outer, inner):
    m = len(inner)
    k = m * len(outer)
    return [[inner[i % m][j % m] if i // m == j // m else outer[i // m][j // m]
             for j in range(k)] for i in range(k)]


def lower():
    done = 0
    two = lambda c: [[None, c], [c, None]]
    ex = 1 if FAULT == 'extra' else 0
    cl = 1 if FAULT == 'clique' else 0
    for r in (0, 1, 2):
        for n in range(2, 6):
            for m in range(2, n + 1):
                size = 2 * n + m - 2
                if 2 ** r * size > 26:
                    continue
                col = layers([2 * n - 1 + cl, m - 1 + ex], ['blue', 'green'])
                for i in range(1, r + 1):
                    col = product(two(i), col)
                need(FAULT or len(col) == 2 ** r * size, 'size')
                need(not mono_cycle(col, 'blue', 2 * n), 'blue cycle')
                need(not mono_cycle(col, 'green', 2 * m), 'green cycle')
                for i in range(1, r + 1):
                    need(not any(mono_cycle(col, i, 2 * l + 1) for l in range(1, 4)), 'odd cycle')
                done += 1
    for n, m, l in itertools.product((2, 3), (2, 3), (2, 3, 4, 5)):     # long odd cycles
        if m > n or 2 * l + n + m > 14:
            continue
        col = layers([2 * l, n - 1, m - 1], [1, 'blue', 'green'])
        need(len(col) == 2 * l + n + m - 2 and not mono_cycle(col, 1, 2 * l + 1)
             and not mono_cycle(col, 'blue', 2 * n) and not mono_cycle(col, 'green', 2 * m),
             'construction with a long odd cycle')
        done += 1
    pent = [[None if i == j else 1 if (i - j) % 5 in (1, 4) else 2 for j in range(5)]
            for i in range(5)]
    for n, m in ((2, 2), (3, 2), (3, 3)):          # l_1 = l_2 = 1
        col = product(pent, layers([2 * n - 1, m - 1], ['blue', 'green']))
        need(len(col) == 5 * (2 * n + m - 2) and not any(mono_cycle(col, c, 3) for c in (1, 2))
             and not mono_cycle(col, 'blue', 2 * n) and not mono_cycle(col, 'green', 2 * m),
             'five copies')
        done += 1
    return '%d coloured complete graphs without forbidden cycles' % done


CHECKS = [('local', local), ('split', split), ('reduction', reduction), ('search', search),
          ('cases', cases), ('blobs', blobs), ('constants', constants), ('vectors', vectors),
          ('lower', lower)]


def run(only=None, quiet=False):
    for name, f in CHECKS:
        if only and name != only:
            continue
        t0 = time.time()
        try:
            msg = f()
        except Failure as e:
            if not quiet:
                print('FAIL  %-10s %s' % (name, e))
            return name
        if not quiet:
            print('ok    %-10s %s  [%.1fs]' % (name, msg, time.time() - t0), flush=True)
    return None


def main():
    global FAULT
    arg = sys.argv[1:]
    if arg == ['--faults']:
        bad = 0
        for FAULT, target in FAULTS.items():
            got = run(only=target, quiet=True)
            print('%-10s %s' % (FAULT, 'caught by ' + got if got == target else 'NOT CAUGHT'))
            bad += got != target
        return 1 if bad else 0
    if len(arg) == 2 and arg[0] == '--fault' and arg[1] in FAULTS:
        FAULT = arg[1]
    elif arg:
        print(__doc__)
        return 2
    got = run()
    print('all checks passed' if got is None else 'a check failed')
    return 0 if got is None else 1


if __name__ == '__main__':
    sys.exit(main())
