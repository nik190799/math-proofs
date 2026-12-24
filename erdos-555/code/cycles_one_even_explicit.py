#!/usr/bin/env python3
"""Checks for Sections 4 (Theorem 2), 5 and 6 of proof-cycles-one-even.md (standard library only).

    python3 cycles_one_even_explicit.py            run all checks (exit 0 if all pass)
    python3 cycles_one_even_explicit.py --fault X   plant fault X; the run must fail (exit 1)
    python3 cycles_one_even_explicit.py --faults    every fault must be caught by its own check

The program tests numbers and small cases. It is not part of the proof.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

FAULT = None
FAULTS = {'weight': 'terminal', 'gamma': 'climb', 'bigword': 'bigwords',
          'root': 'terminal', 'short': 'rotations', 'outside': 'longpath', 'capii': 'paths', 'reserve': 'paths',
          'C2': 'theorem2', 'rho': 'constants', 'n0': 'constants', 'C0': 'constants', 'eps': 'constants'}
CASES = [('i', Fr(1, 20), Fr(167, 100)), ('ii', Fr(1, 12), Fr(1585, 1000))]


class Failure(Exception):
    pass


def need(ok, text):
    if not ok:
        raise Failure(text)


def cube(r, gam):
    words = list(itertools.product('01*', repeat=r))
    om = [w.count('*') for w in words]
    sim = [[all(a == b or '*' in (a, b) for a, b in zip(u, v)) for v in words] for u in words]
    base = 3 if FAULT == 'weight' else 3 - gam      # weight 2 instead of 2-gamma for |x|
    co = [base + (1 + gam) * o for o in om]
    top = (2 if FAULT == 'weight' else 2 - gam) * 2 ** r
    return words, om, sim, co, top


def deficit(x, sim, co, top):
    S = [i for i, a in enumerate(x) if a]
    return top - sum(co[i] * x[i] for i in S) + sum(x[i] * x[j] for i in S for j in S if sim[i][j])


def dist(x, om):
    return sum(abs(a - (o == 0)) for a, o in zip(x, om))


def terminal():
    """def, (11), (13), (10) on random vectors with pairwise distinguishable free words."""
    rnd, cnt = random.Random(1), 0
    for name, gam, W in CASES:
        G = (2 - W) ** 2 - 2 * gam
        for r, tries in ((1, 1500), (2, 2500), (3, 1500)):
            words, om, sim, co, top = cube(r, gam)
            pts = [i for i, o in enumerate(om) if o == 0]
            for _ in range(tries):
                x = [Fr(0)] * len(words)
                p1, p2, pf = rnd.random(), rnd.random() ** 2, rnd.random()
                if rnd.random() < .5:
                    p2 = 0
                for i, o in enumerate(om):
                    if o == 0 and rnd.random() < p1 or rnd.random() < .3 and o == 0:
                        x[i] = Fr(1)
                    if o == 1 and rnd.random() < p2:
                        x[i] = W
                free = []
                for i in rnd.sample(range(len(words)), len(words)):
                    if x[i] == 0 and rnd.random() < pf and all(not sim[i][j] for j in free):
                        cap = 1 if om[i] == 0 else W if om[i] == 1 else om[i] + 3
                        x[i] = cap * Fr(rnd.choice([1, 5, 20, 50, 80, 95, 99]), 100)
                        if rnd.random() < .3:
                            x[i] /= rnd.choice([50, 10 ** 6])
                        free.append(i)
                d = deficit(x, sim, co, top)
                low, phi0 = Fr(0), Fr(0)
                big = [i for i in range(len(words)) if om[i] >= 2 and x[i]]
                for c in pts:
                    z = [x[i] for i in range(len(words)) if om[i] == 1 and sim[c][i] and x[i]]
                    y = sum(x[i] for i in big if sim[c][i])
                    p = x[c]
                    f = (2 - gam) - (3 - gam) * p + p * p - sum(2 * a - a * a / 2 for a in z) \
                        + 2 * p * sum(z) + 2 * sum(a * b for a, b in itertools.combinations(z, 2))
                    phi0 += f
                    low += f + 2 * y * p + y * sum(z)
                    if p == 1 and len(z) == 1:
                        need(f == z[0] ** 2 / 2, 'light point')
                    else:
                        need(1 - p + sum(z) / 2 <= 4 / G * f, 'dist_c <= (4/G) phi_c')
                low += sum(x[i] ** 2 - (3 - gam + (1 + gam) * om[i]) * x[i] for i in big)
                need(d >= low, '(11)')
                need(10 * d >= phi0 + sum(x[i] for i in big), '(13)')
                root = 0 if FAULT == 'root' else math.sqrt(5 * 2 ** r * d)
                need(float(dist(x, om)) <= root + float((40 / G + 10) * d) + 1e-9, '(10)')
                cnt += 1
    return '%d terminal vectors, exact' % cnt


def climb():
    """Coordinate ascent of H_gamma under the caps: def >= 0 and the bound of Lemma 6."""
    rnd, cnt = random.Random(2), 0
    for name, gam, W in CASES:
        if FAULT == 'gamma':
            gam, W = Fr(1, 11), Fr(3, 2) + Fr(1, 11)
        g, w = float(gam), float(W)
        G = (2 - w) ** 2 - 2 * g
        for r, tries in ((1, 200), (2, 300), (3, 25)):
            words, om, sim, co, top = cube(r, gam)
            co, top, n = [float(c) for c in co], float(top), len(words)
            nb = [[j for j in range(n) if sim[i][j] and j != i] for i in range(n)]
            cap = [1 if o == 0 else w if o == 1 else 9 for o in om]
            for _ in range(tries):
                pr = rnd.random()
                x = [cap[i] * rnd.random() if rnd.random() < pr else 0. for i in range(n)]
                for sweep in range(12):
                    d = deficit(x, sim, co, top)
                    need(d > -1e-9, 'def < 0: r=%d def=%g' % (r, d))
                    d = max(d, 0) + 1e-12
                    need(dist(x, om) <= math.sqrt(5 * 2 ** r * d) + (40 / G + 10) * d + 1e-6, 'Lemma 6')
                    cnt += 1
                    for i in rnd.sample(range(n), n):
                        x[i] = min(cap[i], max(0., (co[i] - 2 * sum(x[j] for j in nb[i])) / 2))
    return '%d vectors' % cnt


def bigwords():
    """(12) for all y > 0, exactly, for weight 2..60; the quantity is convex in y on both ranges."""
    for g in (Fr(0), Fr(1, 20), Fr(1, 12)):
        for o in range(2, 61):
            a = Fr(31, 10) - g + (1 + g) * o
            k = Fr(9, 10) * (2 ** o - (1 if FAULT == 'bigword' else 0))
            need(k * Fr(158, 100) >= a, '(12) small y, weight %d' % o)
            need(k * (2 - g) >= a * a / 4, '(12) large y, weight %d' % o)
    return 'weights 2..60'


def rotations():
    """(F1), (F2), (F3) for a longest one-coloured path, random partial 2-colourings, u <= 9."""
    rnd, cnt = random.Random(3), 0
    for _ in range(600):
        u = rnd.randint(6, 9)
        pr, miss = rnd.choice([.3, .5, .6]), rnd.choice([0, 0, .1])
        col = [[None] * u for _ in range(u)]
        mode = rnd.random()
        side = [rnd.random() < .45 for _ in range(u)]
        for a, b in itertools.combinations(range(u), 2):
            c = (side[a] != side[b]) ^ (rnd.random() < .1) if mode < .5 else rnd.random() < pr
            col[a][b] = col[b][a] = None if rnd.random() < miss else int(c)
        best = []
        for c in (0, 1):
            nb = [[b for b in range(u) if col[a][b] == c] for a in range(u)]
            stack = [(a,) for a in range(u)]
            while stack:
                w = stack.pop()
                if len(w) > len(best):
                    best, red = w, c
                stack.extend(w + (b,) for b in nb[w[-1]] if b not in w)
        if FAULT == 'short':
            best = best[:-1]
        q, blue = len(best), 1 - red
        out = [d for d in range(u) if d not in best]
        R = {d: {k for k in range(q) if col[d][best[k]] == red} for d in out}
        for d in out:
            need(not R[d] & {0, q - 1} and all(k + 1 not in R[d] for k in R[d]), '(F1)')
            for a, b in itertools.combinations([k + 1 for k in R[d]], 2):
                need(col[best[a]][best[b]] != red, '(F2)')
            for e in out:
                if e != d and col[d][e] == red:
                    need(not R[e] & {k + h for k in R[d] for h in (1, 2)}, '(F3)')
                    cnt += 1
    return '600 colourings, %d red pairs outside the path' % cnt


def longpath():
    """The numbers of Step 1 of Lemma 7, in units of q; e stands for rounding."""
    th, e = Fr(1, 50000), Fr(1, 10 ** 15)
    F = lambda a: Fr(a, 1000)
    Dsz = F(620 if FAULT == 'outside' else 650)
    d1, s = F(145), F(494)
    need(Dsz - F(505) >= d1, 'size of D_1')
    need(1 - F(505) - th >= s, 'R(e)')
    need(1 - (2 * s - e) <= F(13) - e, '(14)')
    a0 = F(110)
    k, A = F(383), F(380)
    need(s - a0 - th >= k + e and A <= k and s <= 2 * k - e and Dsz - d1 >= A + e, 'Jackson, case 1')
    X = s - A
    need(a0 + th < X and 2 * A + X + d1 > 1 + e, 'case 1')
    N = 20000
    for i in range(N + 1):
        al = a0 + (s - a0) * Fr(i, N) if i % 50 == 0 or i < 50 else None
        if al is None:
            continue
        m = max(Fr(0), F(363) - al) + e
        used = 2 * m + 3 * e
        need(s + al - F(13) - th > used + e, 'case 2, f with a red neighbour in D_1')
        need(d1 + s - al - 2 * th > used + e, 'case 2, other f')
        need(Dsz - d1 - e > m, 'enough f')
        need(s + d1 + al + m - 13 * th - 9 * e > Fr(1001, 1000), 'length, case 2')
    return 'all in range'


def paths():
    """The numbers of Step 2 and of the end of Lemma 7, in units of n, 1/n replaced by 2^-100."""
    e, th = Fr(1, 2 ** 100), Fr(1, 50000)
    F = lambda a: Fr(a, 10000)
    need(2 / th / 2 ** 26 < F(15), 'removed points')
    lo = [F(33399), F(31599 if FAULT == 'capii' else 31699)]
    for low, (name, gam, W) in zip(lo, CASES):
        need(low + F(1) <= 2 * W, 'cap W')
        u = low - F(15)
        q1 = 2 * (1 + gam) + e
        if name == 'i':
            need(u * u / 4 - u * e - Fr(1, 2 ** 27) > (Fr(3, 2)) * u / 2, 'q >= 1.5n')
            need(u - F(20200) >= Fr(65, 100) * F(20200), 'Step 1 applies')
            q0 = F(20200)
        else:
            need(u - e - th >= 3 * F(31700) / 4, 'minimum degree')
            q0 = 2 * u / 3 - e
            need(q0 > F(21120), 'q')
        Dl = u - q1
        need(Dl >= F(10016), '|D| >= 1.0016n')
        t = (3 if FAULT == 'reserve' else 5) * th + e
        A = 1 + t + e
        need(3 * (Fr(1, 10) + 2 * th) < 1, '(F4)')
        for q in (q0, q1):
            k = Fr(199, 200) * (q / 2 - th) - th + t
            need(k >= A and k >= F(10040), 'Jackson: |A| <= k')
            need(Fr(199, 200) * q + e + t <= 2 * k - 2 * e, 'Jackson: |B| <= 2k-2')
            need(Fr(1, 10) * (Fr(1, 200) - e / q) - th >= F(4), 'reserve')
            need(2 * th ** 2 / (q / 200) >= Fr(7, 10 ** 8), 'Hoeffding')
        need(2 * t < F(4), 'links use at most 2t points of the reserve')
        need(Dl - A > 2 * th + t + e, 'links through D')
        need(2 * A - t >= 2 + e, 'length')
    return 'all in range'


def theorem2():
    """g(2^{r+2} n) <= eps n/8 at n = C, and the estimate in the proof of Theorem 2."""
    for r in range(1, 201):
        for le in (0, 1, 3, 10, 50, 400, 3000):                   # eps = 2^-le
            L = (le + math.log2(4 * r + 5) + 2 * r + 6) * math.log(2)
            lnC = (9 if FAULT == 'C2' else 11) * math.log(2) + 2 * math.log(L) + le * math.log(2) + 3 * L
            lnp = L + math.log(5 * L + 1)
            tot = 2 * (r + 2) * math.log(2) + 2 * lnC + lnp
            need(math.log(168 * L * tot) <= lnC - le * math.log(2) - 3 * L, 'r=%d eps=2^-%d' % (r, le))
            need(tot <= 12 * L and L > 7.7, 'estimate')
            need(lnC >= (r + 4 + le) * math.log(2), 'n >= 2^{r+4}/eps')
    x = 7.7
    need((4 * math.log(x) + math.log(5 * x + 1)) / x < 1.6 and 168 * 12 < 2 ** 11, 'end')
    return 'r = 1..200, eps = 1 .. 2^-3000'


def constants():
    """Section 6 for r = 1..200, with base 2 logarithms, and the induction step."""
    l2 = math.log(2)
    add = lambda *a: max(a) + math.log2(sum(2.0 ** max(-900, b - max(a)) for b in a))
    last, tight = None, 99
    for r in range(1, 201):
        rho = -(3 * r + (27 if FAULT == 'rho' else 30)) - math.log2(r)
        Lam = -rho * l2
        n = 12 * r + (135 if FAULT == 'n0' else 136)
        C0 = 2 * math.log2(r) + 3 * r + (34 if FAULT == 'C0' else 36)
        s = math.log2(5 * Lam) - rho
        lnp = Lam + math.log(5 * Lam + 1)
        need(rho <= -math.log2(250) and 4 * r + 5 <= 9 * r, 'rho')
        need(1 + C0 >= s and Lam <= 25.6 * r and C0 >= math.log2(3) + r - 1, '(C1) r=%d' % r)
        need(C0 < n, 'range of l not empty')
        lnN2p = 2 * (r + 1 + n) * l2 + lnp
        g = math.log2(21 * Lam) - 3 * rho + math.log2(lnN2p)
        need(math.log2(5 * Lam + 1) - rho <= 2 - 2 * rho, 'p <= X')
        need(g <= -2 * r - 26 + n, '(C2) r=%d' % r)
        T = math.log2(21 * Lam * r ** 3 * ((26 * r + 274) * l2 + lnp))
        tight = min(tight, r + 20 - T)
        need(FAULT == 'n0' or abs((T - (r + 20)) - (g - (n - 2 * r - 26))) < 1e-6, 'T(r)')
        ratios = (Lam / r, (26 * r + 274) / r, lnp / r)
        need(last is None or all(a < b for a, b in zip(ratios, last)), 'monotone')
        last = ratios
        need(math.log2(4 * r + 5) - 1 + rho + 2 * r + 2 <= -r - 25, '(C3) r=%d' % r)
        need(2 * r <= n - 10 and r + 9 + math.log2(r) <= n, '(C4)')
        eps = add(2 + math.log2(4 * r + 5) + rho + 2 * r, math.log2(3) + r - n, r + 1 - 2 * r - 26)
        E = -r - (21 if FAULT == 'eps' else 23)
        need(eps <= E, 'def(y) <= eps, r=%d' % r)
        for name, gam, W in CASES:
            G = float((2 - W) ** 2 - 2 * gam)
            need(G > (.0088 if name == 'i' else .0055), 'G')
            need(math.sqrt(5 * 2.0 ** (r + E)) + (40 / G + 10) * 2.0 ** E + 2.0 ** E <= 1 / 400, '(P)')
    need((8 / 7) ** 5 < 2, 'induction')
    # Section 7, in units of n
    mu, tiny = Fr(1, 1000), Fr(1, 10 ** 6)
    need(2 / mu / 2 ** 26 <= Fr(1, 10000), 'cores')
    need(2 * (1 - Fr(1, 400)) - Fr(1, 10000) - mu >= Fr(199, 100), 'W_tau')
    need(1 + 2 * mu + tiny < Fr(1994, 1000), 'E1')
    need(Fr(52, 10000) + mu <= Fr(1, 50), 'Z')
    need(1 + Fr(1, 12) + 2 * mu + tiny < Fr(11, 10), 'E3')
    return 'r = 1..200, least room in (C2): %.2f bits' % tight


CHECKS = [terminal, climb, bigwords, rotations, longpath, paths, theorem2, constants]


def run(verbose=True):
    bad = []
    for f in CHECKS:
        try:
            m = f()
            if verbose:
                print('ok    %-10s %s' % (f.__name__, m))
        except Failure as e:
            bad.append(f.__name__)
            if verbose:
                print('FAIL  %-10s %s' % (f.__name__, e))
    return bad


if __name__ == '__main__':
    if '--faults' in sys.argv:
        good = True
        for FAULT, want in FAULTS.items():
            bad = run(False)
            print('%-8s caught by %s%s' % (FAULT, bad, '' if want in bad else '   MISSED by ' + want))
            good &= want in bad
        sys.exit(0 if good else 1)
    if '--fault' in sys.argv:
        FAULT = sys.argv[sys.argv.index('--fault') + 1]
        if FAULT not in FAULTS:
            sys.exit('unknown fault')
    sys.exit(1 if run() else 0)
