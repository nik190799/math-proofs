#!/usr/bin/env python3
"""Tests for proof-cycles-polynomial-length.md.

Part 1 checks every numerical condition of Sections 4 to 9 with interval
arithmetic for many pairs (k, eps).  Part 2 tests the combinatorial lemmas on
small cases with integers and fractions.  For every test false versions are
tried too, and they must be caught.  Standard library only, fixed seeds.  The
proof does not depend on this program.  Exit status 1 if a test fails.
"""
import itertools
import random
import sys
from decimal import (Context, Decimal as Dec, ROUND_CEILING, ROUND_FLOOR,
                     ROUND_HALF_EVEN, MAX_EMAX, MIN_EMIN)
from fractions import Fraction as Fr
from math import comb

failed = False
HALF = Fr(1, 2)


def report(name, count, bad, caught):
    """bad: violations of the true statement; caught: dict of false versions."""
    global failed
    ok = count > 0 and bad == 0 and all(v > 0 for v in caught.values())
    failed |= not ok
    extra = ''.join('; false version (%s) caught %d times' % kv for kv in caught.items())
    print('%-4s %s: %d cases, %d violations%s' % ('ok' if ok else 'FAIL', name, count, bad, extra), flush=True)


# ------------------------------------------------------------------ intervals
PREC = 50
DN = Context(prec=PREC, rounding=ROUND_FLOOR, Emax=MAX_EMAX, Emin=MIN_EMIN)
UP = Context(prec=PREC, rounding=ROUND_CEILING, Emax=MAX_EMAX, Emin=MIN_EMIN)
NE = Context(prec=PREC, rounding=ROUND_HALF_EVEN, Emax=MAX_EMAX, Emin=MIN_EMIN)


class I:
    """Interval of positive numbers (or any numbers for + and -)."""
    __slots__ = ('a', 'b')

    def __init__(self, a, b=None):
        if isinstance(a, Fr):
            p, q = Dec(a.numerator), Dec(a.denominator)
            self.a, self.b = DN.divide(p, q), UP.divide(p, q)
        else:
            a = Dec(a)
            self.a, self.b = DN.plus(a), UP.plus(a if b is None else Dec(b))

    @staticmethod
    def of(x):
        return x if isinstance(x, I) else I(x)

    @staticmethod
    def raw(a, b):
        r = I.__new__(I)
        r.a, r.b = a, b
        return r

    def __add__(s, o):
        o = I.of(o)
        return I.raw(DN.add(s.a, o.a), UP.add(s.b, o.b))

    def __sub__(s, o):
        o = I.of(o)
        return I.raw(DN.subtract(s.a, o.b), UP.subtract(s.b, o.a))

    def __rsub__(s, o):
        return I.of(o) - s

    def __mul__(s, o):
        o = I.of(o)
        assert s.a >= 0 and o.a >= 0
        return I.raw(DN.multiply(s.a, o.a), UP.multiply(s.b, o.b))

    def __truediv__(s, o):
        o = I.of(o)
        assert s.a >= 0 and o.a > 0
        return I.raw(DN.divide(s.a, o.b), UP.divide(s.b, o.a))

    def __rtruediv__(s, o):
        return I.of(o) / s

    def __pow__(s, n):
        r = I(1)
        for _ in range(n):
            r = r * s
        return r

    __radd__, __rmul__ = __add__, __mul__

    def ln(s):      # Decimal.ln is correctly rounded, so one step outwards is enough
        return I.raw(NE.next_minus(NE.ln(s.a)), NE.next_plus(NE.ln(s.b)))

    def sqrt(s):
        return I.raw(NE.next_minus(NE.sqrt(s.a)), NE.next_plus(NE.sqrt(s.b)))

    def ceil(s):    # contains the ceiling
        x, y = (v.to_integral_value(rounding=ROUND_CEILING) for v in (s.a, s.b))
        return I.raw(x, y) if x == y else I.raw(s.a, UP.add(s.b, Dec(1)))

    def floor(s):   # contains the floor
        return I.raw(max(Dec(0), DN.subtract(s.a, Dec(1))), s.b)

    def max(s, o):
        return I.raw(max(s.a, o.a), max(s.b, o.b))


def le(a, b):
    return I.of(a).b <= I.of(b).a


def conditions(k, eps, mult, fault=''):
    """Names of the conditions of the page that are not verified for (k, eps) and n = mult*n_0."""
    bad = set()

    def need(c, name):
        if not c:
            bad.add(name)
    K, e = I(k), I(eps)
    q = kap = e / (K * 5)
    D = 3 * k * k
    l = (1 / q).ln()
    t = l * (4 if fault == 'sample 4 for 40' else 40) / q
    mreal = t * D
    m = mreal.ceil()
    rho = q / (K * m * (5 if fault == 'rho without 5' else 25))
    Lam = (1 / rho).ln()
    n0 = I('1.01e12') * Lam ** 3 / (K * kap ** 4 * rho ** (6 if fault == 'rho^6 for rho^7' else 7))
    n = n0.ceil() * mult
    if fault == 'n = k^37 eps^-18':
        n = K ** 37 / e ** 18
    need(le(q, Fr(1, 10)) and D >= 12 and le(rho, Fr(1, 250)) and le(K * rho, 1), '8.1')
    # Section 4
    N1, N2 = K * n, (K * 2 + e * Fr(9, 10)) * n + 1
    need(le(N2, K * n * 3), 'N')
    tau = K * rho * 5
    need(le(tau, q / (m * 5) * Fr(10000001, 10000000)), 'tau')      # equality, up to rounding
    for N in (N1, N2):
        need(le(m * 20 / q, N), 'N>=20m/q')
        need(le(m * m / N + tau * m * m * 2 + 1, q * (mreal - D) / 2), '(1)')
    need(le(I(D) * (((m + D) / D).ln() + 1) + I(4).ln(), q * (mreal - D) / 8), 'union bound')
    need(le((1 + t + Fr(1, 12)).ln() + 1 + Fr(36, 10), q * (t - 1) / 8), 'exponent -3.6')
    # Sections 5 and 7, for the smallest, a middle and the largest h
    sig = Lam / I(2).ln() + 2
    need(le(sig, Lam * Fr(181, 100)), 'sigma')
    p = I.raw(DN.subtract((Lam * 5 / rho).a, Dec(2)), UP.add((Lam * 5 / rho).b, Dec(1)))
    for h in (n * 2 + 1, n * K * 2, n * K * 3):
        g = (p - 1) * ((h * h * p).ln() * 4 / rho ** 2).ceil()
        need(le(g, h), '(5)')
        rest = (sig * 16 / rho ** 2 * (h * h * 16).ln() + sig + (h * h * p * 4).ln() * 32 / rho ** 2
                + p * 8 / rho ** 2 + 1)
        need(le(rest * Fr(102, 100), kap * n / 16), '(6)')
        need(le(Lam * 104250, kap * rho ** 2 * n), '(7)')
        J1 = kap * rho ** 2 * n / (Lam * 2085)
        J = J1.floor()
        need(le(1, J) and le(50, J1 * Fr(1000001, 1000000)), 'J')
        r = (J * 72 / rho ** 2).max((h * h * 16).ln() * 16 / rho ** 2).ceil()
        r0 = ((h * h * p * 4).ln() * 32 / rho ** 2).max(p * 8 / rho ** 2).ceil()
        need(le(sig * r + r0, kap * n / 8) and le(sig * r + r0, h), 'reservoirs')
        v = n * (kap * Fr(3, 8) + 1)
        c = kap ** 3 * rho ** 6 * n / (I('6e11') * Lam ** 3 * h)
        if fault == 'cap times 3':
            c = c * 3
        L = (Lam * 7000 / (kap * rho ** 2)).ceil()
        E = (c * L * h * v * 2).sqrt()
        need(le(v * 2 / L + E + 1, J), 'number of paths')
        need(le(v * 2 / L + E, kap * n * Fr(3, 4)), 'number of edges')
        need(le(p + 1, n), 'p<n')
        dele = (kap / 2 + 1) * n * 4 / (c * kap)
        need(le(dele, I('2.5200001e12') * Lam ** 3 * h / (kap ** 4 * rho ** 6)), 'deleted in Lemma 5')
    need(le(I('2.52e12') * Lam ** 3 * N1 / (kap ** 4 * rho ** 6), rho * N1 * N1 * Fr(5, 2)), 'deleted edges')
    need(le(e * Fr(9, 10) + 1 / n, 1) and k * (2 * k + 1) <= D, 'labels')
    need(le(q * 9, 1) and le(1, e * n / 10), 'end of 8.3')
    # Section 8.4
    Y = (K * 5 / e).ln()
    need(le(1 / rho, K ** 5 * Y * (75001 if fault == '75001 for 75007' else 75007) / e ** 2), '75007')
    need(le(Lam, Y * Fr(675, 100)), '6.75')
    A = I('2.6e51') * K ** 38 * Y ** 10 / e ** 18
    u = K / e
    need(le(n0, A) and le(A, I('2e59') * u ** 40), 'size of n_0')
    # Sections 8.5, 8.6
    l6 = (K * K * 6).ln()
    nb = K ** 3 * l6 * 800 / e ** 3
    need(le(nb, A) and le(nb, I('2e59') * u ** 40), '(b) contains (a)')
    M = (K ** 3 * l6 * 384 / e ** 2) + 1
    need(le(M, K ** 3 * l6 * 400 / e ** 2) and le(M, e * nb / 2 * Fr(1000001, 1000000)), '(10)')
    need(4 * k * k + k < 6 * k * k, 'labels in Lemma 6')
    return bad


def test_constants():
    ks = [2, 3, 4, 5, 6, 8, 10, 17, 24, 50, 100, 1000] + [10 ** j for j in (5, 9, 30, 74, 200, 600)]
    es = [Fr(10 ** 9 - 1, 10 ** 9), Fr(9, 10), Fr(1, 2), Fr(1, 3), Fr(1, 10)] + [Fr(1, 10 ** j) for j in (2, 4, 9, 30, 100, 400)]
    cases, bad = 0, set()
    for k in ks:
        for e in es:
            for mult in (1, 1000, 10 ** 30, 10 ** 400):
                cases += 1
                bad |= conditions(k, e, mult)
    faults = {}
    for f in ('sample 4 for 40', 'rho without 5', 'rho^6 for rho^7', 'cap times 3', 'n = k^37 eps^-18', '75001 for 75007'):
        faults[f] = sum(bool(conditions(k, e, 1, f)) for k in ks[:8] for e in es[:6])
    if bad:
        print('     not verified:', sorted(bad))
    report('1 constants of Sections 4 to 8, intervals', cases, len(bad), faults)
    # single numbers, and Section 9
    bad, seen = [], []

    def need(c, name):
        seen.append(name)
        if not c:
            bad.append(name)
    ln = lambda x: I(x).ln()
    need(le(I('1.01e12') * I('6.75') ** 3 * 625 * I(75007) ** 7, '2.6e51'), 'factor of n_0')
    need(le(I('2.6e51') * I('3.33') ** 10 * 444, '2e59'), '2e59')
    need(le(ln(5), ln(2) * Fr(233, 100)), 'ln 5')
    e1 = 1 / I.raw(Dec('0.36787944117'), Dec('0.36787944118'))
    need(le(ln(Dec('2.718281828')), 1) and le(1, ln(Dec('2.718281829'))), 'e')
    need(le((I(5) / e1) ** 10, 444), '444')
    need(le(ln(75007) - ln(5) * 5, '3.179') and le(I('3.179') + ln(10).ln(), ln(10) * Fr(175, 100)), '6.75 at Y = ln 10')
    need(le(ln(40) + 1 + Dec('0.0145'), '4.71') and le(ln(10).ln() + Dec('8.37'), ln(10) * 4), 'exponent')
    need(le(Fr(72 * 181, 208500) + Fr(100, 1632), Fr(1, 8)), 'reservoir')
    need(le(I(Fr(2 * 7001 * 10375, 10000)) / I('6e11'), I('1.557e-4') ** 2), 'E')
    need(le(Fr(2075, 7000000), Fr(2965, 10 ** 7)) and 2085 * (2965 + 1557) < 943 * 10 ** 4, '0.943')
    need(145 ** 18 * 18 ** 10 > 26 * 10 ** 50, '145')
    z = 2024 * 2025
    k3 = 43 * 10 ** 28
    need(le(ln(6 * k3 * k3) * 200 * z ** 3, 2 * 10 ** 24) and 2 * 10 ** 24 < k3, 'Corollary 3')
    need(421092986271999999868440949588 < k3, 'k_0')
    for k in ks:
        for n in (10 ** 60, 10 ** 200, 10 ** 2000):          # Corollary 1, 18th powers
            K, l = I(k), ln(n)
            D18 = I(145) ** 18 * K ** 38 * l ** 10 * I(n) ** 17
            if D18.b < Dec(n) ** 18 if n < 10 ** 300 else D18.b < UP.power(Dec(n), 18):
                # eps^18 = D18/n^18; ln(5k/eps) = ln(5k) + ln(n) - ln(D18)/18
                Y = ln(5 * k) + l - D18.ln() / 18
                need(le(Y, l / 18), 'Corollary 1, Y')
                need(le(I('2.6e51') * K ** 38 * Y ** 10, D18 / I(n) ** 17), 'Corollary 1')
    if bad:
        print('     not verified:', bad)
    report('1 single numbers, Corollaries 1 and 3', len(seen), len(bad), {
        '442 for 444': int(not le((I(5) / e1) ** 10, 442)), '120 for 145': int(not 120 ** 18 * 18 ** 10 > 26 * 10 ** 50)})


# ------------------------------------------------------------------ exact linear programs
def simplex(A, b, c):
    """max c.w with A w <= b, w >= 0, b >= 0.  Fractions, Bland's rule.  Returns value, w, dual y."""
    R, C = len(A), len(c)
    T = [[Fr(x) for x in A[i]] + [Fr(int(i == j)) for j in range(R)] + [Fr(b[i])] for i in range(R)]
    z = [-Fr(x) for x in c] + [Fr(0)] * (R + 1)
    B = [C + i for i in range(R)]
    while True:
        j = next((j for j in range(C + R) if z[j] < 0), None)
        if j is None:
            break
        rows = [(T[i][-1] / T[i][j], B[i], i) for i in range(R) if T[i][j] > 0]
        i = min(rows)[2]
        pv = T[i][j]
        T[i] = [x / pv for x in T[i]]
        for r in range(R):
            if r != i and T[r][j]:
                f = T[r][j]
                T[r] = [x - f * y for x, y in zip(T[r], T[i])]
        f = z[j]
        z = [x - f * y for x, y in zip(z, T[i])]
        B[i] = j
    w = [Fr(0)] * C
    for i, v in enumerate(B):
        if v < C:
            w[v] = T[i][-1]
    return z[-1], w, z[C:C + R]


# ------------------------------------------------------------------ cards
def meet(x, y):
    return any(a[0] == b[0] and a[1] + b[1] >= 1 for a, b in zip(x, y))


def stars(k, wrong=False):
    """the deck of Lemma 1; labels 0, 1 for a_i, b_i"""
    T = []
    for i in range(k - 1):
        for s in (0, 1):
            x = [(s, Fr(1)) if c == i else (s, Fr(0)) if c < i or wrong else (1 - s, Fr(0)) for c in range(k - 1)]
            T.append(x + [(i, HALF)])
    return T


def loads(T, w):
    d = {}
    for x, u in zip(T, w):
        for c, (l, v) in enumerate(x):
            d[c, l] = d.get((c, l), 0) + u * v
    return d


def best_weight(T):
    """largest weight with the types T, and the dual solution per label"""
    lab = sorted({(c, x[c][0]) for x in T for c in range(len(x))})
    A = [[x[c][1] if x[c][0] == l else 0 for x in T] for c, l in lab]
    val, w, y = simplex(A, [1] * len(lab), [1] * len(T))
    return val, w, dict(zip(lab, y))


def random_legal(k, rng, tries, nl=3):
    P = []
    for _ in range(tries):
        x = tuple((rng.randrange(nl), rng.choice((Fr(0), Fr(0), HALF, Fr(1)))) for _ in range(k))
        if x not in P and meet(x, x) and all(meet(x, y) for y in P):
            P.append(x)
    return P


TWO = [[(0, HALF), (0, Fr(0))], [(1, Fr(0)), (0, Fr(1))]]        # the deck of weight 3 for k = 2


def test_decks():
    bad = cnt = wrong = 0
    for k in range(2, 13):
        T = stars(k)
        cnt += 1
        bad += not (all(meet(x, y) for x in T for y in T) and max(loads(T, [1] * len(T)).values()) == 1 and len(T) == 2 * k - 2)
        F = stars(k, True)
        wrong += not all(meet(x, y) for x in F for y in F)
    rng = random.Random(2)
    noD = 0
    for _ in range(400):
        k = rng.choice((2, 3, 4))
        P = random_legal(k, rng, 120, rng.randint(1, 3))
        if not P:
            continue
        w = [Fr(rng.randint(0, 9)) for _ in P]
        mx = max(loads(P, w).values())
        if mx == 0:
            continue
        w = [u / mx for u in w]
        lab = {}
        for x, u in zip(P, w):
            for c, (l, v) in enumerate(x):
                lab.setdefault((c, l), [Fr(0)] * 3)[int(2 * v)] += u
        W = sum(w)
        left = sum(a * b * sum(s[0] == t[0] and s[1] + t[1] >= 1 for s, t in zip(x, y))
                   for x, a in zip(P, w) for y, b in zip(P, w))
        D = sum(H * (2 - H) + Q * (2 - 2 * H - Q) + 2 * Z * (1 - H) for Z, Q, H in lab.values())
        cnt += 1
        bad += not (left == 2 * k * W - D and D >= 0 and W * W <= left and W <= 2 * k)
        noD += left != 2 * k * W
    report('2 Lemma 1: the deck of weight 2k-2, and the identity', cnt, bad, {'labels not exchanged': wrong, 'D left out': noD})


def longest_cycle(n, edges):
    nb = [0] * n
    for a, b in edges:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    best = 0
    for s in range(n):
        ok = ~((1 << s) - 1)
        layer, size = {1 << s: 1 << s}, 1
        while layer:
            nxt = {}
            for S, ends in layer.items():
                if size >= 3 and ends & nb[s]:
                    best = max(best, size)
                while ends:
                    x = ends & -ends
                    ends ^= x
                    m = nb[x.bit_length() - 1] & ok & ~S
                    while m:
                        y = m & -m
                        m ^= y
                        nxt[S | y] = nxt.get(S | y, 0) | y
            layer, size = nxt, size + 1
    return best


def colouring(T, w, n):
    V = []
    for i, u in enumerate(w):
        x = u * n
        V += [i] * (-(-x.numerator // x.denominator) - 1)
    col = [[] for _ in T[0]]
    for a, b in itertools.combinations(range(len(V)), 2):
        x, y = T[V[a]], T[V[b]]
        c = next(c for c in range(len(x)) if x[c][0] == y[c][0] and x[c][1] + y[c][1] >= 1)
        col[c].append((a, b))
    return len(V), col


def test_colourings():
    cnt = bad = 0
    for T, w, n in ((TWO, [Fr(2), Fr(1)], 3), (TWO, [Fr(2), Fr(1)], 4), (stars(3), [Fr(1)] * 4, 3), (stars(3), [Fr(1)] * 4, 4),
                    (stars(4), [Fr(1)] * 6, 3)):
        N, col = colouring(T, w, n)
        cnt += 1
        bad += N < sum(w) * n - len(T) or max(longest_cycle(N, E) for E in col) >= 2 * n
    N, col = colouring(TWO, [Fr(2), Fr(3, 2)], 4)
    report('2 (Q3): colourings made from decks, longest one-coloured cycles', cnt, bad,
           {'load 3/2 allowed': int(max(longest_cycle(N, E) for E in col) >= 8)})


# ------------------------------------------------------------------ Lemma 2
def union_sum(D, q, factor):
    """binom(m+D, D) * P(Bin(m-D, q) <= q(m-D)/2) <= 1/4 ?  Exact integers."""
    l = float((1 / I(q)).ln().b)
    m = int(D * factor / float(q) * l) + 1
    n, (p, d) = m - D, (q.numerator, q.denominator)
    top = (q * n / 2).numerator // (q * n / 2).denominator
    t = s = (d - p) ** n
    for i in range(top):
        t = t * (n - i) * p // ((i + 1) * (d - p))
        s += t
    return 4 * comb(m + D, D) * s <= d ** n


def solve(A, b):
    n = len(A)
    M = [list(map(Fr, r)) + [Fr(c)] for r, c in zip(A, b)]
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i]), None)
        if p is None:
            return None
        M[i], M[p] = M[p], M[i]
        f = M[i][i]
        M[i] = [x / f for x in M[i]]
        for r in range(n):
            if r != i and M[r][i]:
                f = M[r][i]
                M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return [r[-1] for r in M]


def test_sampling():
    bad = cnt = few = 0
    for D, q in ((12, Fr(1, 10)), (12, Fr(1, 15))):
        cnt += 1
        bad += not union_sum(D, q, 40)
        few += not union_sum(D, q, 5)
    rng = random.Random(3)
    short = 0
    for _ in range(25):          # every least sum is reached at one of the binom(m+D, D) solutions y(S, Z)
        k, D = 2, 5
        lab = [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)]
        m = rng.randint(2, 4)
        P = []
        while len(P) < m:
            x = [(rng.randrange(2), rng.choice((Fr(0), HALF, Fr(1)))), (rng.randrange(3), rng.choice((Fr(0), HALF, Fr(1))))]
            if meet(x, x):
                P.append(x)
        rows = [[x[c][1] if x[c][0] == l else Fr(0) for c, l in lab] for x in P]
        best, best1, pairs = None, None, 0
        for s in range(min(m, D) + 1):
            for S in itertools.combinations(range(m), s):
                for Z in itertools.combinations(range(D), D - s):
                    pairs += 1
                    y = solve([rows[i] for i in S] + [[int(j == l) for j in range(D)] for l in Z], [1] * s + [0] * (D - s))
                    if y and min(y) >= 0 and all(sum(a * b for a, b in zip(y, r)) >= 1 for r in rows):
                        if best is None or sum(y) < best:
                            best = sum(y)
                        if s <= 1 and (best1 is None or sum(y) < best1):
                            best1 = sum(y)
        val = best_weight(P)[0]
        cnt += 1
        bad += pairs != comb(m + D, D) or best != val
        short += best1 != val
    # sampling from damaged paired stars: the conclusion N <= M B/(1-q') with q' the share of violators of y
    for _ in range(12):
        k = rng.choice((3, 4))
        T = stars(k)
        V = [list(T[rng.randrange(len(T))]) for _ in range(400)]
        for x in V:
            if rng.random() < .02:
                c = rng.randrange(k)
                x[c] = (x[c][0], rng.choice((Fr(0), HALF, Fr(1))))
        V = [tuple(x) for x in V]
        load = loads(V, [1] * len(V))
        B = max(load.values())
        idx = [rng.randrange(len(V)) for _ in range(25)]
        keep = []
        for i in idx:
            if i not in keep and meet(V[i], V[i]) and all(meet(V[i], V[j]) for j in keep):
                keep.append(i)
        types = list({V[i] for i in keep})
        val, w, y = best_weight(types)
        viol = sum(sum(y.get((c, l), 0) * v for c, (l, v) in enumerate(x)) < 1 for x in V)
        cnt += 1
        bad += not (len(V) - viol <= B * sum(y.values()) and sum(y.values()) == val and max(loads(types, w).values()) <= 1)
    report('3 Lemma 2: union bound, vertices, duality', cnt, bad, {'5 for 40 in t': few, 'at most one tight point': short})


# ------------------------------------------------------------------ Lemma 3
def double_cover(h, E):
    return [(u, h + v) for a, b in E for u, v in ((a, b), (b, a))]


def masks(n, E):
    nb = [0] * n
    for a, b in E:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    return nb


bits = lambda x: bin(x).count('1')


def best_rho(f, nb):
    """largest rho with (3), over all sets Z"""
    cut, best = [0] * (1 << f), None
    for Z in range(1, 1 << f):
        x = Z & -Z
        i = x.bit_length() - 1
        cut[Z] = cut[Z ^ x] + bits(nb[i]) - 2 * bits(nb[i] & (Z ^ x))
        if Z < (1 << f) - 1:
            r = Fr(cut[Z], bits(Z) * (f - bits(Z)))
            best = r if best is None or r < best else best
    return best


def growth(nb, a, f, rho):
    """the sets Z_1, Z_2, ..., Z_I of Section 5"""
    Z = [(1 << a) | nb[a]]
    while 4 * bits(Z[-1]) < 3 * f:
        z = Z[-1]
        new = sum(1 << x for x in range(f) if not z >> x & 1 and 2 * bits(nb[x] & z) >= rho * bits(z))
        if not new:
            return Z, False
        Z.append(z | new)
    return Z, True


def scale(z, rho, f):
    j = 0
    while z >= 2 ** (j + 1) * rho * f:
        j += 1
    return j


def test_growth():
    rng = random.Random(4)
    cnt = bad = single = ten = 0
    graphs = [(0, 5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 2)]), (1, 9, [(i, i + 1) for i in range(8)]), (1, 10, [(i, i + 1) for i in range(9)])]
    for _ in range(26):
        h = rng.randint(4, 5)
        graphs.append((0, h, [(i, j) for i in range(h) for j in range(i) if rng.random() < .8]))
        a, b = rng.randint(2, 4), rng.randint(3, 6)
        graphs.append((1, a + b, [(i, a + j) for i in range(a) for j in range(b) if rng.random() < .7]))
    for bip, h, E in graphs:
        f, F = (h, E) if bip else (2 * h, double_cover(h, E))
        nb = masks(f, F)
        if not bip:
            for _ in range(20):
                X, Y = rng.getrandbits(h), rng.getrandbits(h)
                e = sum((X >> u & 1) != (Y >> v & 1) for a, b in E for u, v in ((a, b), (b, a)))
                Z = X | Y << h
                cnt += 1
                bad += e != sum((Z >> a & 1) != (Z >> b & 1) for a, b in F)
                U = X | Y
                single += e != 2 * sum((U >> a & 1) != (U >> b & 1) for a, b in E)
        rho = best_rho(f, nb)
        if not rho:
            continue
        for a in range(f):
            Z, ok = growth(nb, a, f, rho)
            cnt += 1
            bad += not ok or bits(Z[0]) < rho * f
            sc = {}
            for s, t in zip(Z, Z[1:]):
                d = bits(t) - bits(s)
                bad += 2 * d < rho * (f - bits(s))
                ten += d < 5 * rho * (f - bits(s))
                j = scale(bits(s), rho, f)
                sc[j] = sc.get(j, 0) + 1
            bad += any(c > 9 * 2 ** j for j, c in sc.items())
    report('4 Section 5: (3), growth (4) and scales, all sets Z', cnt, bad, {'graph itself for the double cover': single, 'ten times the growth': ten})


def is_path(nb, P):
    return len(set(P)) == len(P) and all(nb[a] >> b & 1 for a, b in zip(P, P[1:]))


def joins(nbH, h, bip, rho, r, J, rng, reuse=False):
    """the construction of Lemma 3 (i); returns the list of paths (or None where it gets stuck) and the reservoir"""
    f = h if bip else 2 * h
    nb = nbH if bip else [x << h for x in nbH] + list(nbH)
    Z = [growth(nb, a, f, rho) for a in range(f)]
    assert all(ok for _, ok in Z)
    Z = [z for z, _ in Z]
    top = max(scale(bits(z), rho, f) for zs in Z for z in zs[:-1]) if any(len(z) > 1 for z in Z) else 0
    pts = list(range(h))
    rng.shuffle(pts)
    R = [set(pts[i * r:(i + 1) * r]) for i in range(top + 2)]       # the last one is R'
    allR = set().union(*R)
    used, out = set(), []
    rest = [x for x in range(h) if x not in allR]
    for _ in range(J):
        a, b = rng.sample(rest, 2)
        I = Z[a][-1] & Z[b][-1]
        x = next((x for x in range(f) if I >> x & 1 and x % h in R[-1] and x % h not in used), None)
        if x is None:
            out.append(None)
            continue
        halves = []
        for c in (a, b):
            P, y = [], x
            while True:
                P.append(y % h)
                used.add(y % h)
                i = next(i for i, z in enumerate(Z[c]) if z >> y & 1)
                if i == 0:
                    break
                S = nb[y] & Z[c][i - 1]
                pool = R[scale(bits(Z[c][i - 1]), rho, f)]
                y = next((y for y in range(f) if S >> y & 1 and y % h in pool and (reuse or y % h not in used)), None)
                if y is None:
                    break
            halves.append(None if y is None else P)
        out.append(None if None in halves else [a] + halves[0][::-1] + halves[1][1:] + [b])
    return out, allR


def test_joins():
    rng = random.Random(5)
    cnt = bad = reuse = small = stuck = 0

    def chain(t, loops):        # blocks in a row; neighbouring blocks are joined completely
        pts = [(i, j) for i, s in enumerate(t) for j in range(s)]
        return len(pts), [(x, y) for x in range(len(pts)) for y in range(x) if pts[x][0] - pts[y][0] in ((0, 1) if loops else (1,))]
    graphs = [(0, chain([40] * 4, 1), 20, 6), (1, chain([40] * 6, 0), 24, 6), (1, chain([15, 90, 15, 90], 0), 32, 4)]
    for bip, (h, E), r, J in graphs:
        nb = masks(h, E)
        rho = Fr(1, 20)         # (4) and the scales do not need rho to be as small as in the page
        for _ in range(6):
            out, R = joins(nb, h, bip, rho, r, J, rng)
            good = [P for P in out if P]
            inner = [x for P in good for x in P[1:-1]]
            cnt += len(out)
            stuck += len(out) - len(good)
            bad += len(set(inner)) != len(inner) or not set(inner) <= R or not all(is_path(nb, P) and len(P) > 2 for P in good)
            out, _ = joins(nb, h, bip, rho, r, 3 * J, rng, True)
            good = [P for P in out if P]
            inner = [x for P in good for x in P[1:-1]]
            reuse += len(set(inner)) != len(inner)
            out, _ = joins(nb, h, bip, rho, 5, 3 * J, rng)
            small += None in out
    bad += 2 * stuck > cnt
    report('5 Lemma 3 (i): joins through a reservoir', cnt, bad, {'points used twice': reuse, 'reservoir too small': small})


def exact_path(nb, h, a, b, p, R0, rng, theta):
    """Lemma 3 (ii): a path with exactly p edges from a to b through R0, or None"""
    X = [0, sum(1 << x for x in range(h) if nb[a] >> x & 1)]
    for _ in range(p - 1):
        X.append(sum(1 << x for x in range(h) if bits(nb[x] & X[-1]) >= theta * h))
    if not X[p] >> b & 1:
        return None
    P = [b]
    for i in range(p - 1, 0, -1):
        c = [x for x in range(h) if (nb[P[-1]] & X[i] & R0) >> x & 1 and x not in P]
        if not c:
            return None
        P.append(rng.choice(c))
    return P + [a]


def longest_path_greedy(nb, allowed, rng):
    """a long path by extensions and rotations"""
    P = [rng.choice(allowed)]
    S = sum(1 << x for x in allowed)
    for _ in range(3000):
        free = [x for x in allowed if (nb[P[-1]] & S) >> x & 1 and x not in P]
        if free:
            P.append(rng.choice(free))
            continue
        back = [i for i in range(len(P) - 2) if nb[P[-1]] >> P[i] & 1]
        if not back:
            break
        i = rng.choice(back)
        P = P[:i + 1] + P[i + 1:][::-1]
    return P


def test_close():
    rng = random.Random(6)
    cnt = bad = odd = 0
    for bip in (0, 1) * 6:
        h, theta = 120, Fr(1, 12)
        side = [x % 2 for x in range(h)]
        E = [(x, y) for x in range(h) for y in range(x) if (not bip or side[x] != side[y]) and rng.random() < .5]
        nb = masks(h, E)
        R0 = sum(1 << x for x in range(h) if x >= 50)      # 70 points
        p = 8
        P = longest_path_greedy(nb, list(range(50)), rng)
        for target in (20, 28, 36):
            Q = P[:target - p + 1]
            if len(Q) < target - p + 1:
                continue
            T = exact_path(nb, h, Q[-1], Q[0], p, R0, rng, theta)
            cnt += 1
            C = Q + T[::-1][1:-1] if T else []
            bad += not T or len(C) != target or not is_path(nb, C) or not nb[C[-1]] >> C[0] & 1
            if bip:             # an odd number of edges between two points of one side
                odd += exact_path(nb, h, Q[-1], Q[0], p + 1, R0, rng, theta) is None
    report('5 Lemma 3 (ii): a path closed to a cycle of exactly the given length', cnt, bad, {'odd last path in a bipartite graph': odd})


# ------------------------------------------------------------------ Lemma 4
def best_paths(h, arcs, K):
    """largest number of edges of at most K disjoint paths in an acyclic digraph: K augmentations of a unit flow"""
    S, T, edges = 2 * h, 2 * h + 1, []

    def add(a, b, cost):
        edges.extend(([a, b, 1, cost], [b, a, 0, -cost]))
    for x in range(h):
        add(S, x, 0)
        add(x, h + x, 0)
        add(h + x, T, 0)
    for x, y in arcs:
        add(h + x, y, 1)
    total = 0
    for _ in range(K):
        dist, via = [None] * (2 * h + 2), [None] * (2 * h + 2)
        dist[S] = 0
        change = True
        while change:
            change = False
            for i, (a, b, cap, cost) in enumerate(edges):
                if cap and dist[a] is not None and (dist[b] is None or dist[a] + cost > dist[b]):
                    dist[b], via[b] = dist[a] + cost, i
                    change = True
        if not dist[T]:
            break
        total += dist[T]
        x = T
        while x != S:
            edges[via[x]][2] -= 1
            edges[via[x] ^ 1][2] += 1
            x = edges[via[x]][0]
    return total


ceil_fr = lambda x: -(-x.numerator // x.denominator)


def test_paths():
    rng = random.Random(7)
    cnt = bad = fewer = noE = 0
    fixed = [(6, {(0, 1): Fr(1), (2, 3): Fr(1), (4, 5): Fr(1)}, 3), (7, {(0, i): Fr(1, 6) for i in range(1, 7)}, 3)]
    for run in range(16):
        if run < 2:
            h, w, L = fixed[run]
        else:
            h, L = rng.choice(((4, 3), (4, 4), (5, 3), (6, 2), (6, 3)))
            E = [(x, y) for x in range(h) for y in range(x) if rng.random() < .75]
            if not E:
                continue
            w = {e: Fr(rng.randint(1, 6)) for e in E}
            s = max(sum(c for e, c in w.items() if x in e) for x in range(h))
            w = {e: c / s for e, c in w.items()}
        v, cap = sum(w.values()), max(w.values())
        d = [sum(c for e, c in w.items() if x in e) for x in range(h)]
        E2 = 2 * cap * L * h * v                     # E^2
        raws = excs = Fr(0)
        best = None
        for lay in itertools.product(range(L), repeat=h):
            arcs = [(a, b, L * c) for (x, y), c in w.items() for a, b in ((x, y), (y, x)) if lay[b] == lay[a] + 1]
            out, inn = [Fr(0)] * h, [Fr(0)] * h
            for a, b, c in arcs:
                out[a] += c
                inn[b] += c
            raw = sum(c for _, _, c in arcs)
            exc = sum(max(Fr(0), out[x] - d[x]) + max(Fr(0), inn[x] - d[x]) for x in range(h))
            raws += raw
            excs += exc
            o2, i2, Phi = [Fr(0)] * h, [Fr(0)] * h, Fr(0)
            for a, b, c in arcs:
                c = c * min(Fr(1), d[a] / out[a]) * min(Fr(1), d[b] / inn[b])
                o2[a] += c
                i2[b] += c
                Phi += c
            bad += any(o2[x] > d[x] or i2[x] > d[x] for x in range(h)) or Phi < raw - exc
            sent = sum(max(o2[x], i2[x]) for x in range(h)) - Phi
            bad += sent > 2 * v - Phi
            if Phi and rng.random() < 40 / L ** h:
                K = ceil_fr(sent)
                A = [(a, b) for a, b, _ in arcs]
                bad += best_paths(h, A, K) < Phi
                fewer += best_paths(h, A, K - 1) < Phi
            if best is None or Phi > best[0]:
                best = (Phi, [(a, b) for a, b, _ in arcs])
        cnt += 1
        M = L ** h
        bad += raws / M != 2 * v * Fr(L - 1, L) or (excs / M) ** 2 > E2
        x = 2 * v - 2 * v / L - best[0]
        bad += x > 0 and x * x > E2
        noE += best_paths(h, best[1], ceil_fr(2 * v / L)) < 2 * v - 2 * v / L
    report('6 Lemma 4, all layerings', cnt, bad, {'one path fewer': fewer, 'E left out': noE})


# ------------------------------------------------------------------ Lemma 5, first case
def test_cover():
    rng = random.Random(8)
    cnt = bad = count4 = nodel = 0
    graphs = [(10, [(i, 5 + j) for i in range(5) for j in range(5) if i <= j]), (9, [(0, i) for i in range(1, 9)]),
              (11, [(i, j) for i in range(2, 11) for j in range(2, i) if (i - 2) // 3 == (j - 2) // 3] + [(x, y) for y in range(2) for x in range(y + 1, 11)])]
    for _ in range(12):
        h = rng.randint(5, 8)
        graphs.append((h, [(x, y) for x in range(h) for y in range(x) if rng.random() < .55]))
    for h, E in graphs:
        if not E:
            continue
        for c in (Fr(1, 2), Fr(1, 10), Fr(1, 30)):
            A = [[int(x in e) for e in E] for x in range(h)] + [[int(e == g) for e in E] for g in E]
            v0, w, dual = simplex(A, [1] * h + [c] * len(E), [1] * len(E))
            y, z = dual[:h], dual[h:]
            cnt += 1
            bad += sum(y) + c * sum(z) != v0 or any(y[a] + y[b] + s < 1 for (a, b), s in zip(E, z)) or min(y + z) < 0
            for kap in (Fr(1, 10), Fr(1, 2)):
                gone = [s >= kap / 4 for s in z]
                bad += sum(gone) > 4 * v0 / (c * kap)
                count4 += sum(gone) > v0 / (4 * c)
                yy = [u / (1 - kap / 4) for u in y]
                bad += any(yy[a] + yy[b] < 1 for (a, b), g in zip(E, gone) if not g)
                nodel += any(yy[a] + yy[b] < 1 for a, b in E)
    report('7 Lemma 5, first case: capped duality', cnt, bad, {'v_0/(4c) deleted edges': count4, 'no deletion': nodel})
    # the example in the remark: b points joined to everything and complete graphs on t points
    b, t, s = 2, 2, 4
    h = b + t * s
    E = [(x, y) for y in range(b) for x in range(y + 1, h)] + [(x, y) for x in range(b, h) for y in range(b, x) if (x - b) // t == (y - b) // t]
    lc = longest_cycle(h, E)
    cov = simplex([[int(x in e) for e in E] for x in range(h)], [1] * h, [1] * len(E))[0]
    report('7 remark after Lemma 5: no long cycle, large cover', 1, int(lc > b * (t + 1) or cov < Fr(t * s, 2)),
           {'cover at most half the longest cycle': int(cov > Fr(lc, 2))})


# ------------------------------------------------------------------ Section 8.3: groups of components, labels, values
def half_cover(pts, E):
    """least fractional cover with values 0, 1/2, 1 (Koenig's theorem in the double cover)"""
    nb = {x: [] for x in pts}
    for a, b in E:
        nb[a].append(b)
        nb[b].append(a)
    left, right = {}, {}

    def aug(x, seen):
        for y in nb[x]:
            if y not in seen:
                seen.add(y)
                if y not in right or aug(right[y], seen):
                    right[y], left[x] = x, y
                    return True
        return False
    size = sum(aug(x, set()) for x in pts)
    A, B = {x for x in pts if x not in left}, set()
    todo = list(A)
    while todo:
        x = todo.pop()
        for y in nb[x]:
            if y not in B:
                B.add(y)
                if right[y] not in A:
                    A.add(right[y])
                    todo.append(right[y])
    y = {x: HALF * ((x not in A) + (x in B)) for x in pts}
    assert 2 * sum(y.values()) == size and all(y[a] + y[b] >= 1 for a, b in E)
    return y


def components(N, E):
    par = list(range(N))

    def root(x):
        while par[x] != x:
            x = par[x]
        return x
    for a, b in E:
        par[root(a)] = root(b)
    C = {}
    for x in range(N):
        C.setdefault(root(x), []).append(x)
    return list(C.values())


def test_labels():
    rng = random.Random(9)
    cnt = bad = full = lost = 0
    for _ in range(150):
        k, N = rng.choice((2, 3, 4)), rng.randint(6, 20)
        T = stars(k) if k > 2 else TWO
        kind = [rng.randrange(len(T)) for _ in range(N)]
        noise = rng.choice((0, .05, .3))
        col = [[] for _ in range(k)]
        for a, b in itertools.combinations(range(N), 2):
            x, y = T[kind[a]], T[kind[b]]
            ok = [c for c in range(k) if x[c][0] == y[c][0] and x[c][1] + y[c][1] >= 1]
            col[rng.choice(ok) if rng.random() >= noise else rng.randrange(k)].append((a, b))
        comps = []
        for E in col:
            comps.append([])
            for K in components(N, E):
                s = set(K)
                comps[-1].append(half_cover(K, [e for e in E if e[0] in s]))
        B = max(sum(y.values()) for cs in comps for y in cs)

        def group(limit):
            card, groups, top = [[None] * k for _ in range(N)], 0, 0
            for c, cs in enumerate(comps):
                gr = [[sum(y.values()), [y]] for y in cs]
                while True:
                    gr.sort(key=lambda g: g[0])
                    if len(gr) < 2 or gr[1][0] > limit:
                        break
                    u, v = gr.pop(1), gr.pop(0)
                    gr.append([u[0] + v[0], u[1] + v[1]])
                groups = max(groups, len(gr))
                top = max(top, gr[-1][0] if gr else 0, max(g[0] for g in gr))
                for l, g in enumerate(gr):
                    for y in g[1]:
                        for x, val in y.items():
                            card[x][c] = (l, val)
            return card, groups, top
        card, groups, top = group(B / 2)
        cnt += 1
        bad += top > B or groups >= Fr(N) / B + 1
        bad += not all(meet(card[a], card[b]) for a, b in itertools.combinations(range(N), 2))
        zero = [x for x in range(N) if not meet(card[x], card[x])]
        bad += len(zero) > 1
        types = list({tuple(x) for x in card if meet(x, x)})
        bad += N - len(zero) > B * best_weight(types)[0]
        full += group(B)[2] > B
        shifted = [[(l, v) if v < 1 else (l, HALF) for l, v in x] for x in card]
        lost += not all(meet(shifted[a], shifted[b]) for a, b in itertools.combinations(range(N), 2))
    report('8 Section 8.3: groups, labels and values for random colourings', cnt, bad, {'unite up to B': full, 'values 1 replaced by 1/2': lost})


# ------------------------------------------------------------------ Lemma 6
def test_dilution():
    """Lemma 6 for the deck of Lemma 1: exact probability that the load of a label is too large"""
    cnt = bad = few = 0
    for k, eta in ((2, Fr(1)), (3, Fr(1)), (3, Fr(1, 2)), (4, Fr(1))):
        W = 2 * k - 2
        for factor in (24, 1):
            m = int((I(k) ** 3 * I(6 * k * k).ln() * factor / I(eta) ** 2).b) + 1
            lim = (1 + eta / (2 * k)) * m / W
            total = Fr(0)
            for val, prob, number in ((1, Fr(1, W), W), (HALF, Fr(2, W), k - 1)):       # labels a_i, b_i and c_i
                top = lim / val
                top = top.numerator // top.denominator
                p, d = prob.numerator, prob.denominator
                if p == d:
                    continue                # the sum is m/2 always
                t = s = (d - p) ** m
                for i in range(min(top, m)):
                    t = t * (m - i) * p // ((i + 1) * (d - p))
                    s += t
                total += number * (1 - Fr(s, d ** m))
            if factor == 24:
                cnt += 1
                bad += total * 6 * k * k > 4 * k * k + k or not W / (1 + eta / (2 * k)) >= W - eta
            else:
                few += total >= 1 or total * 6 * k * k > 4 * k * k + k
    report('9 Lemma 6: exact tails for the deck of Lemma 1', cnt, bad, {'1 for 24': few})


if __name__ == '__main__':
    test_constants()
    test_decks()
    test_colourings()
    test_sampling()
    test_growth()
    test_joins()
    test_close()
    test_paths()
    test_cover()
    test_labels()
    test_dilution()
    print('FAILED' if failed else 'ALL TESTS PASSED')
    sys.exit(1 if failed else 0)
