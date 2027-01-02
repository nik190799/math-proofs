#!/usr/bin/env python3
"""Checks for the page proof-cycles-four-colours-explicit.md.

Python 3.8 or newer, standard library only, deterministic, less than a minute.
All decisions are made with integers and fractions. Logarithms are enclosed
between two fractions. Floating point numbers are only printed.

  1  constants and the conditions (N1) to (N7) at n = 10^248, and why each of
     them holds for all larger n; the conditions of Lemma 6
  2  the thresholds of Section 6, all at most 1000
  3  the determinant bound of Section 2
  4  the costs of all cards against all 217 labelled decks of the list, and
     the inequalities for one card in Sections 3 and 5
  5  the identities of Sections 2, 3 and 5 on examples with fixed seeds
Every part also runs false versions. The program fails if one is not caught.
"""
import itertools
import random
import sys
from fractions import Fraction as F
from math import ceil

failures = []


def report(name, good, extra=''):
    print(('ok    ' if good else 'FAIL  ') + name + (('   ' + extra) if extra else ''))
    if not good:
        failures.append(name)


# ---------------------------------------------------------------- logarithms
def atanh_log(y, terms=70):
    """fractions lo <= ln y <= hi for 1 <= y <= 2, from ln y = 2 artanh((y-1)/(y+1))"""
    z = (y - 1) / (y + 1)
    s, power = F(0), z
    for j in range(terms):
        s += power / (2 * j + 1)
        power *= z * z
    rest = power / ((2 * terms + 1) * (1 - z * z))
    return 2 * s, 2 * (s + rest)


LN2 = atanh_log(F(2))


def ln(x):
    """fractions lo <= ln x <= hi with hi - lo < 2^-150, for a fraction x >= 1"""
    x = F(x)
    assert x >= 1
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / F(2) ** k
    if y < 1:
        y, k = 2 * y, k - 1
    assert 1 <= y < 2 and k >= 0
    below = F(int(y * 2 ** 200), 2 ** 200)          # below <= y < below + 2^-200
    above = min(below + F(1, 2 ** 200), F(2))
    lo = atanh_log(below)[0] + k * LN2[0]
    hi = atanh_log(above)[1] + k * LN2[1]
    lo, hi = F(int(lo * 2 ** 180), 2 ** 180), F(int(hi * 2 ** 180) + 1, 2 ** 180)
    assert 0 <= hi - lo < F(1, 2 ** 150)
    return lo, hi


# ------------------------------------------------- part 1: the constants
def constants(q=F(1, 2 ** 34), kappa=F(1, 2 ** 36), theta=F(1, 2 ** 40),
              e1=F(1, 2 ** 31), eta=F(1, 1000), c_rho=101, c_tau=20):
    lo, hi = ln(1 / q)
    m = ceil(24 * 40 / q * lo)
    assert m == ceil(24 * 40 / q * hi)              # so m is known exactly
    rho = q / (c_rho * m)
    tau = c_tau * rho
    return dict(q=q, kappa=kappa, theta=theta, e1=e1, eta=eta, m=m, rho=rho, tau=tau,
                Lam=ln(1 / rho), f=1 - 2 * tau / theta)


def conditions(c, n):
    """list of (name, holds at n, holds then for all larger n, left/right)

    Two forms occur.
    'up'   : A <= a*n + b with a > 0. The right side grows with n.
    'down' : A + B/n <= C with B >= 0. The left side falls when n grows.
    'free' : n does not occur.
    """
    q, kappa, theta, e1, eta = c['q'], c['kappa'], c['theta'], c['e1'], c['eta']
    m, rho, tau, f = c['m'], c['rho'], c['tau'], c['f']
    L0, L1 = c['Lam']
    out = []

    def up(name, A, a, b):
        out.append((name, A <= a * n + b, a > 0, A / (a * n + b) if a * n + b > 0 else None))

    def down(name, A, B, C, strict=False):
        lhs = A + F(B) / n
        out.append((name, lhs < C if strict else lhs <= C, B >= 0, lhs / C if C else None))

    def free(name, A, C, strict=False):
        out.append((name, A < C if strict else A <= C, True, F(A) / C if C else None))

    up('(N1) cost of the cover lemma', F(1008, 1000) * 10 ** 12 * L1 ** 3 / (kappa ** 4 * rho ** 7), 6, -3)
    free('(N2) rho <= 1/250', rho, F(1, 250))
    free('(N2) Lambda >= 15.4', F(154, 10), L0)
    free('(N2) q <= 1/10', q, F(1, 10))
    free('(N2) kappa <= 1/10', kappa, F(1, 10))
    free('(N3) 0 < f', 0, f, True)
    free('(N3) pairs that do not meet', tau, q / (5 * m) * f * f)
    up('(N4) size of the sampled set', 20 * m / q, 6 * f, -3 * f)
    t = (1 - q) * f / (1 + kappa)                     # 6 - t*(6-3/n) < e1
    down('(N5) a listed deck exists', 6 - 6 * t, 3 * t, e1, True)
    down('(N6) first choice of points', 5 * (6 * kappa + 54 * theta), 15, F(2, 3) - F(65, 100))
    down('(N7) second choice of points', 5 * (6 * kappa + F(7200, 65) * tau) + 72 * tau / eta, 15, eta)
    up('(9) large n', 10 ** 12 * L1 ** 3 / (kappa ** 4 * rho ** 6), 1, 0)
    return out


def lemma6_direct(c, n):
    """conditions of Lemma 6 at the worst h = 12n, with the exact definitions bounded above"""
    L1, rho, kappa = c['Lam'][1], c['rho'], c['kappa']
    p = 5 * L1 / rho + 1
    sigma = c['Lam'][1] / LN2[0] + 2
    h = 12 * n
    g = p * (4 / rho ** 2 * ln(h * h * p)[1] + 1)
    bracket = (16 * sigma / rho ** 2 * ln(F(16 * h * h))[1] + sigma
               + 32 / rho ** 2 * ln(4 * h * h * p)[1] + 8 * p / rho ** 2 + 1)
    return [('(6)', g <= 2 * n), ('(7)', F(102, 100) * bracket <= kappa * n / 16),
            ('(8)', 104250 * L1 <= kappa * rho ** 2 * n)]


def part1():
    n0 = 10 ** 248
    c = constants()
    print('m = %d   1/rho = %.5e   Lambda = %.4f   tau = %.4e' %
          (c['m'], float(1 / c['rho']), float(c['Lam'][0]), float(c['tau'])))
    for name, holds, persists, ratio in conditions(c, n0):
        report(name, holds and persists, 'left/right = %.12g' % float(ratio))
    for name, holds in lemma6_direct(c, n0):
        report('Lemma 6, %s, direct, 2n < h <= 12n' % name, holds)
    # single numbers that the page uses in its hand estimates
    L0, L1 = c['Lam']
    report('numbers of Section 4', c['m'] == 388682926240764
           and F(6177, 100) < L0 and L1 < F(6178, 100) and F(674, 100) * 10 ** 26 < 1 / c['rho'] < F(675, 100) * 10 ** 26
           and F(296, 100) < c['tau'] * 10 ** 26 < F(297, 100))
    omega2 = 6 * c['kappa'] + F(7200, 65) * c['tau'] + F(3, n0)
    report('numbers of Theorem 4', 5 * omega2 < F(44, 10 ** 11) and 36 * c['tau'] < F(11, 10 ** 25)
           and 6 * c['kappa'] < F(874, 10 ** 13))
    # false versions
    bad = {
        'n = 10^247': (constants(), 10 ** 247, '(N1)'),
        'q = 2^-33': (constants(q=F(1, 2 ** 33)), n0, '(N5)'),
        'q = 2^-35': (constants(q=F(1, 2 ** 35)), n0, '(N1)'),
        'kappa = 2^-35': (constants(kappa=F(1, 2 ** 35)), n0, '(N5)'),
        'kappa = 2^-37': (constants(kappa=F(1, 2 ** 37)), n0, '(N1)'),
        'gap 2^-32': (constants(e1=F(1, 2 ** 32)), n0, '(N5)'),
        'theta = 2^-13': (constants(theta=F(1, 2 ** 13)), n0, '(N6)'),
        'theta = 2^-80': (constants(theta=F(1, 2 ** 80)), n0, '(N3)'),
        '99 instead of 101': (constants(c_rho=99), n0, '(N3)'),
        'tau = 25 rho': (constants(c_tau=25), n0, '(N3)'),
        'eta = 10^-10': (constants(eta=F(1, 10 ** 10)), n0, '(N7)'),
    }
    for label, (cc, n, where) in bad.items():
        broken = [r[0] for r in conditions(cc, n) if not r[1]]
        report('false version caught: ' + label, any(b.startswith(where) for b in broken), ', '.join(broken))


# ------------------------------------------------- part 2: the thresholds of Section 6
def threshold_list(eta):
    """(place, a, b): the condition is a*n >= b. Put in the same order as the table of Section 6."""
    return [
        ('1 a colour with n/8 neighbours', (F(2, 3) - eta) / 4 - F(1, 8), 0),
        ('2 insertion, v- and v+', F(1, 8) - 3 * eta, 2),
        ('3 insertion, u', 1 - 5 * eta, 2),
        ('4 Lemma 11, h <= 0.76n', F(1, 100), F(1, 2)),
        ('5 Lemma 11, 0.76n <= (1-eta)n-11', 1 - eta - F(76, 100), 11),
        ('6 Lemma 11, h-2eta n >= (h+2)/2', F(1, 4) - 4 * eta, 2),
        ('7 Lemma 11, the point z', 1 - 3 * eta, 12),
        ('8 Lemma 11, h/3+2 <= 0.51n', F(1, 100), F(7, 3)),
        ('9 Lemma 11, 0.51n <= (2/3-eta)n-10', F(2, 3) - eta - F(51, 100), 10),
        ('10 Lemma 11, h/6 >= 4.5+2eta n', F(1, 12) - 2 * eta, F(9, 2)),
        ('11 Lemma 12, six points', F(1, 8), 6),
        ('12 Lemma 12, lengths, r = 2', F(1, 2), 4),
        ('13 Lemma 12, lengths, r = 3', F(1, 6), 4),
        ('14 Rule 1', F(1, 3) - 8 * eta, 0),
        ('15 (F1) degrees', 1 - 6 * eta, 1),
        ('16 (F2) degrees', 1 - 4 * eta, 1),
        ('17 (A1) the point z', 2 - 6 * eta, 2),
        ('18 (A1) lengths', F(1, 2), 7),
        ('19 (A2) the points u_s', 1 - 4 * eta, 0),
        ('20 (A2) degrees', 1 - 7 * eta, 1),
        ('21 (A3) insertion', F(1, 8) - 51 * eta, 1),
        ('22 (A3) degrees', 1 - 18 * eta, 1),
    ]


TABLE = [1, 17, 3, 50, 47, 9, 13, 234, 65, 56, 48, 8, 24, 1, 2, 2, 2, 14, 1, 2, 14, 2]


def part2():
    least = []
    good = True
    for name, a, b in threshold_list(F(1, 1000)):
        good = good and a > 0
        if a > 0:
            least.append(max(1, ceil(F(b) / a)))
    report('Section 6: 22 thresholds, a*n >= b with a > 0', good and least == TABLE,
           'least n: ' + ' '.join(map(str, least)))
    report('Section 6: all at most 1000', good and max(least) <= 1000, 'largest %d' % max(least))
    report('false version caught: eta = 1/408', any(a <= 0 for _, a, b in threshold_list(F(1, 408))))


# ------------------------------------------------- part 3: the determinant bound
def det(M):
    M = [[F(x) for x in row] for row in M]
    n, d = len(M), F(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i]), None)
        if piv is None:
            return F(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            if M[r][i]:
                t = M[r][i] / M[i][i]
                for k in range(i, n):
                    M[r][k] -= t * M[i][k]
    return d


def solve(M, rhs):
    n = len(M)
    A = [[F(x) for x in row] + [F(b)] for row, b in zip(M, rhs)]
    for i in range(n):
        piv = next(r for r in range(i, n) if A[r][i])
        A[i], A[piv] = A[piv], A[i]
        t = A[i][i]
        A[i] = [x / t for x in A[i]]
        for r in range(n):
            if r != i and A[r][i]:
                t = A[r][i]
                A[r] = [x - t * y for x, y in zip(A[r], A[i])]
    return [row[n] for row in A]


def det_bound_square(p, a, W):
    """square of the bound for |det B| with p cards, shift a and weight W"""
    row = max(g * (2 - a) ** 2 + b * (1 - a) ** 2 + (p - g - b) * a * a
              for g in range(5) for b in range(5 - g) if g + b <= p)
    return row ** p / (1 - a * W / 2) ** 2


def part3():
    a, W0 = F(8, 17), F(599, 100)
    report('at most 17 labels of load 1', max(T for T in range(25) if 2 * T < 36) == 17)
    row = max(g * (2 - a) ** 2 + b * (1 - a) ** 2 + (17 - g - b) * a * a for g in range(5) for b in range(5 - g))
    report('longest row, squared, is 208/17', row == F(208, 17))
    bounds = [det_bound_square(p, a, W0) for p in range(1, 18)]
    report('|det B| < 2^32 for p <= 17 and W >= 5.99', max(bounds) < F(2) ** 64 and max(bounds) < 4291036387 ** 2,
           'bound %.3f, 2^32 = %d' % (float(max(bounds)) ** .5, 2 ** 32))
    report('the factor |1-4W/17| grows with W', 4 * W0 / 17 > 1)
    report('false version caught: p = 18', det_bound_square(18, a, W0) > F(2) ** 64)
    report('false version caught: no shift', det_bound_square(17, F(0), W0) > F(2) ** 64)
    report('false version caught: 2^31', max(bounds) > F(2) ** 62)
    # the identities of Section 2 on random integer matrices of the right kind
    rng = random.Random(1)
    seen = bad = odd = 0
    while seen < 300:
        p = rng.randint(3, 9)
        colour = [rng.randrange(4) for _ in range(p)]
        B = [[0] * p for _ in range(p)]
        for r in range(p):
            for col in range(4):
                ks = [k for k in range(p) if colour[k] == col]
                if ks:
                    B[r][rng.choice(ks)] = rng.choice((0, 1, 2, 2))
        d = det(B)
        if d == 0:
            continue
        seen += 1
        w = solve([list(t) for t in zip(*B)], [2] * p)       # B^T w = 2*1
        W = sum(w)
        z = W * d / 2
        aa = F(rng.randint(1, 9), 10)
        shifted = det([[x - aa for x in r] for r in B])
        bad += z.denominator != 1 or shifted != d * (1 - aa * W / 2) or d.denominator != 1
        if W != 6:
            bad += abs(6 - W) < F(2) / abs(d)
            odd += abs(6 - W) < F(7, 2) / abs(d)
    report('Cramer and the shift on 300 matrices', bad == 0)
    report('false version caught: 7/2 instead of 2', odd > 0)


# ------------------------------------------------- part 4: all cards, all listed decks
# a card is a tuple of four pairs (label, doubled value); the label 9 stands for all labels outside the deck
def meets_in(x, y):
    return [c for c in range(4) if x[c][0] == y[c][0] and x[c][1] + y[c][1] >= 2]


def plane():
    S = [tuple((i if d == 0 else (j - (d - 1) * i) % 3, 1) for d in range(4)) for i in range(3) for j in range(3)]
    return S, {(c, l): 1 for c in range(4) for l in range(3)}, [F(2, 3)] * 9      # cards, doubled prices, weights


def stars(signs, values):
    """signs[i,j] + signs[j,i] = 1; values[i] = doubled values of A_i^0, A_i^1 at P_i"""
    S, y = [], {}
    for i in range(3):
        for e in range(2):
            x = [None] * 4
            x[i] = (e, 2)
            for j in range(3):
                if j != i:                       # A_i^e lies at K(j,f) with e = f + s_ji
                    x[j] = ((e - signs[j, i]) % 2, 0)
            x[3] = (i, values[i][e])
            S.append(tuple(x))
        if values[i] == (1, 1):
            y[3, i], y[i, 0], y[i, 1] = 2, 1, 1
        else:
            h = 0 if values[i] == (2, 0) else 1
            y[3, i], y[i, h], y[i, 1 - h] = 1, 1, 2
    return S, y, [F(1)] * 6


def all_decks():
    yield plane() + (True,)
    for s01, s02, s12 in itertools.product((0, 1), repeat=3):
        s = {(0, 1): s01, (1, 0): 1 - s01, (0, 2): s02, (2, 0): 1 - s02, (1, 2): s12, (2, 1): 1 - s12}
        for v in itertools.product(((1, 1), (2, 0), (0, 2)), repeat=3):
            yield stars(s, v) + (False,)


def deck_ok(S, y, w):
    load = {}
    for x, wx in zip(S, w):
        for c in range(4):
            load[c, x[c][0]] = load.get((c, x[c][0]), 0) + wx * x[c][1] / 2
    return (len(set(S)) == len(S) and all(len(meets_in(a, b)) == 1 for a, b in itertools.combinations(S, 2))
            and sum(w) == 6 and sum(y.values()) == 12 and set(load) == set(y) and all(v == 1 for v in load.values()))


def cards_against(S, y, is_plane):
    """returns (least 4*cost outside S among cards that meet S, cards of S have cost 1,
    violations, largest ratios) where u = 4*(cost-1) in G and 4*cost outside G"""
    opts = [[(9, 0)] + [(l, v) for (cc, l) in sorted(y) if cc == c for v in range(3)] for c in range(4)]
    mask = [{o: sum(1 << i for i, x in enumerate(S) if x[c][0] == o[0] and x[c][1] + o[1] >= 2)
             for o in opts[c]} for c in range(4)]
    price = [{o: y.get((c, o[0]), 0) * o[1] for o in opts[c]} for c in range(4)]
    full, SS = (1 << len(S)) - 1, set(S)
    least, unit, bad, count = 99, True, 0, 0
    top = low = val = F(0)
    for z in itertools.product(*opts):
        cost = price[0][z[0]] + price[1][z[1]] + price[2][z[2]] + price[3][z[3]]       # 4*cost
        met = mask[0][z[0]] | mask[1][z[1]] | mask[2][z[2]] | mask[3][z[3]]
        if z in SS:
            unit = unit and cost == 4 and (met | 1 << S.index(z)) == full
            continue
        inside = met == full
        if inside:
            least, count = min(least, cost), count + 1
        u = cost - 4 if inside else cost
        vmax = max(z[c][1] for c in range(4))                     # doubled value at a label of S
        bad += 2 * vmax > 4 * u                                   # value <= 4*(cost-1), and <= 4*cost outside G
        if not inside:
            bad += 2 * vmax > 2 * u                               # value <= 2*cost
        elif u > 0:
            val = max(val, F(2 * vmax, u))
        if is_plane:
            for p in S:
                zeta = sum(z[c][1] for c in range(4) if z[c][0] == p[c][0])            # doubled
                t = 4 * zeta - cost                               # 4*(2 zeta - cost)
                bad += t > 15 * u or t < -5 * u
                if inside and u > 0:
                    top, low = max(top, F(t, u)), min(low, F(t, u))
    return least, unit, bad, count, val, top, low


def part4():
    decks = weak = 0
    least, good, bad = 99, True, 0
    vals, tops, lows = [], [], []
    for S, y, w, is_plane in all_decks():
        decks += 1
        good = good and deck_ok(S, y, w)
        a, unit, b, count, val, top, low = cards_against(S, y, is_plane)
        good = good and unit and count > 0
        least, bad = min(least, a), bad + b
        vals.append(val)
        if is_plane:
            tops.append(top)
            lows.append(low)
    report('217 labelled decks: legal, loads 1, one common colour', good and decks == 217)
    report('every other card that meets the deck costs at least 5/4', least == 5, 'least cost %s' % F(least, 4))
    report('inequalities for one card (4; 2; 15 and 5)', bad == 0,
           'largest ratios %s, %s, %s' % (max(vals), tops[0], lows[0]))
    report('false version caught: cost >= 3/2', least < 6)
    report('false version caught: 3 for 4, 14 for 15', max(vals) > 3 and tops[0] > 14)
    # without s_ij + s_ji = 1 the six cards are not a deck of the list
    s = {(0, 1): 0, (1, 0): 0, (0, 2): 0, (2, 0): 1, (1, 2): 0, (2, 1): 1}
    report('false version caught: wrong signs', not deck_ok(*stars(s, ((1, 1),) * 3)))
    # wrong prices for a pair with the values 1 and 0
    s[1, 0] = 1
    S, y, w = stars(s, ((2, 0), (1, 1), (1, 1)))
    y[3, 0], y[0, 0], y[0, 1] = 2, 1, 1
    r = cards_against(S, y, False)
    report('false version caught: wrong prices', not r[1] or r[0] < 5)


# ------------------------------------------------- part 5: identities
def part5():
    rng = random.Random(2)
    # pairs that meet at one label: H^2+2HQ+2HI+Q^2 = 2(H+Q+I) - D
    good = True
    for _ in range(500):
        H = F(rng.randint(0, 20), 20)
        Q = 2 * (1 - H) * F(rng.randint(0, 20), 20)
        I = F(rng.randint(0, 40), 20)
        D = H * (2 - H) + Q * (2 - 2 * H - Q) + 2 * I * (1 - H)
        good = good and H * H + 2 * H * Q + 2 * H * I + Q * Q == 2 * (H + Q + I) - D and D >= 0
        if 2 * H + Q == 2:
            good = good and D >= H and H + Q == 2 - H
    report('identity for the pairs at one label', good)
    # constants of Theorem 3
    u, d = F(4), F(2)
    each = d + 4 * u
    stars_total, plane_total = each + u, (2 * 3 * each + 9 * (1 + u)) / 3 + u
    report('constants 18, 22 and 55 of Theorem 3', (each, stars_total, plane_total) == (18, 22, 55))
    # point systems around a deck: identity (12) and the block bounds of Section 5
    good, tests, sharp, wrong = True, 0, F(0), 0
    decks = list(all_decks())
    for run in range(400):
        S, y, w, is_plane = decks[0] if run % 2 == 0 else decks[1 + rng.randrange(216)]
        opts = [[(9, 0)] + [(l, v) for (cc, l) in sorted(y) if cc == c for v in range(3)] for c in range(4)]
        n = 30 * rng.randint(1, 4)
        number = {x: int(wx * n) - rng.randint(0, 3) for x, wx in zip(S, w)}
        for _ in range(rng.randint(0, 6)):
            if rng.random() < .5:
                z = tuple(rng.choice(o) for o in opts)
            else:
                z = list(rng.choice(S))
                c = rng.randrange(4)
                z[c] = rng.choice(opts[c])
                z = tuple(z)
            number[z] = number.get(z, 0) + rng.randint(1, 3)
        N = sum(number.values())
        L = {K: sum(F(k * z[K[0]][1], 2) for z, k in number.items() if z[K[0]][0] == K[1]) for K in y}
        B = max(L.values()) + rng.randint(0, 2)
        cost = {z: F(sum(y.get((c, z[c][0]), 0) * z[c][1] for c in range(4)), 4) for z in number}
        G = {z: all(z == x or meets_in(z, x) for x in S) for z in number}
        g = sum(k for z, k in number.items() if not G[z])
        om = 6 * B - N + g
        terms = (sum(F(y[K], 2) * (B - L[K]) for K in y)
                 + sum(k * (cost[z] - 1) for z, k in number.items() if G[z] and z not in S)
                 + sum(k * cost[z] for z, k in number.items() if not G[z]))
        good = good and terms == om
        wrong += terms != 6 * B - N                          # the same without the term r
        outside = sum(k for z, k in number.items() if z not in S)
        good = good and outside <= g + 4 * om and g <= om and outside <= 5 * om
        for x in S:
            k = number.get(x, 0)
            tests += 1
            if is_plane:
                good = good and F(2, 3) * B - 5 * om <= k <= F(2, 3) * B + F(5, 3) * om
                if om:
                    sharp = max(sharp, (F(2, 3) * B - k) / om)
            else:
                good = good and B - 4 * om <= k <= B
    report('identity and block bounds on 400 point systems (%d blocks)' % tests, good)
    report('false version caught: 1/3 for 5 in the plane', sharp > F(1, 3), 'largest ratio %.3f' % float(sharp))
    report('false version caught: (12) without r', wrong > 0)


def main():
    for title, part in (('1. numbers at n = 10^248', part1), ('2. thresholds', part2), ('3. determinant', part3),
                        ('4. all cards', part4), ('5. identities', part5)):
        print('--- ' + title)
        part()
    if failures:
        print('FAILED: ' + '; '.join(failures))
        return 1
    print('ALL CHECKS PASSED: (N1)-(N7) and the conditions of Lemma 6 at n = 10^248 and beyond, 22 thresholds '
          'below 1000, the determinant bound 2^32, all cards against 217 decks, the identities, all false versions caught')
    return 0


if __name__ == '__main__':
    sys.exit(main())
