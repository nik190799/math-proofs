#!/usr/bin/env python3
"""Checks for the page proof-cycles-several-even.md (standard library only, exact arithmetic).

    python3 cycles_several_even.py            run all checks (exit 0 if all pass)
    python3 cycles_several_even.py --fault X  plant fault X; the run must fail (exit 1)
    python3 cycles_several_even.py --faults   plant every fault in turn; exit 0 only if
                                              each one is caught by the check it aims at

The program tests numbers and small cases.  It is not part of the proof.  The certificate for
Theorem H, which is part of the proof, has its own checker cycles_several_even_certificate.py.
"""
import itertools
import random
import sys
import time
from fractions import Fraction as Fr

FAULT = None
FAULTS = {  # fault -> check that has to catch it
    'hub': 'loss', 'zero': 'loss', 'cover': 'loss', 'plane': 'classes', 'weight': 'words',
    'twice': 'edges', 'cap': 'points', 'slope': 'points', 'identity': 'small', 'end': 'small',
    'claim': 'cells', 'adjacent': 'cells', 'value': 'systems', 'onehole': 'systems',
    'kappa': 'constants', 'sample': 'constants', 'part': 'lower', 'hubs': 'lower',
}
HALF = Fr(1, 2)


class Failure(Exception):
    pass


def need(ok, text):
    if not ok:
        raise Failure(text)


# ------------------------------------------------ fractional matchings and covers
def half_cover(k, adj, weight=None):
    """Least cover of a graph on 0..k-1 by values 0, 1/2, 1 (as numbers 0, 1, 2), from a
    maximum flow in the bipartite double graph.  adj[a] may contain a (a loop)."""
    weight = weight or [1] * k
    left, right = list(weight), list(weight)
    flow = [[0] * k for _ in range(k)]
    while True:
        seenl = {a: None for a in range(k) if left[a]}
        seenr = {}
        todo, end = list(seenl), None
        while todo and end is None:
            a = todo.pop()
            for b in adj[a]:
                if b in seenr:
                    continue
                seenr[b] = a
                if right[b]:
                    end = b
                    break
                for c in range(k):
                    if flow[c][b] and c not in seenl:
                        seenl[c] = b
                        todo.append(c)
        if end is None:
            break
        path, b = [], end
        while True:
            a = seenr[b]
            path.append((a, b, 1))
            b = seenl[a]
            if b is None:
                break
            path.append((a, b, -1))
        amount = min([left[a], right[end]] + [flow[x][y] for x, y, d in path if d < 0])
        for x, y, d in path:
            flow[x][y] += d * amount
        left[a] -= amount
        right[end] -= amount
    value = sum(map(sum, flow))                      # twice the fractional matching number
    cover = [(a not in seenl) + (a in seenr) for a in range(k)]
    need(sum(c * w for c, w in zip(cover, weight)) == value, 'duality')
    need(all(cover[a] + cover[b] >= 2 for a in range(k) for b in adj[a]), 'not a cover')
    return value, cover


def components(k, adj):
    seen, out = set(), []
    for a in range(k):
        if a in seen:
            continue
        comp, todo = {a}, [a]
        while todo:
            for b in adj[todo.pop()]:
                if b not in comp:
                    comp.add(b)
                    todo.append(b)
        seen |= comp
        out.append(sorted(comp))
    return out


# ------------------------------------------------ Lemma 2
def loss():
    rng = random.Random(1)
    n = 0
    for _ in range(4000):
        k = rng.randint(2, 10)
        dens = rng.random()
        adj = [set() for _ in range(k)]
        hubs = rng.randint(0, 3)
        for a, b in itertools.combinations(range(k), 2):
            if (a < hubs and rng.random() < .8) or rng.random() < dens / 2:
                adj[a].add(b)
                adj[b].add(a)
        comps = components(k, adj)
        data = []
        for comp in comps:
            idx = {a: j for j, a in enumerate(comp)}
            data.append(half_cover(len(comp), [{idx[b] for b in adj[a]} for a in comp]))
        two_nu = max(2, max(v for v, _ in data)) + rng.choice([0, 0, 1, 3])
        nu = Fr(two_nu, 2)
        for comp, (v, cover) in zip(comps, data):
            if len(comp) <= two_nu:
                cover = [1] * len(comp)                     # small component: all values 1/2
            h, i = cover.count(2), cover.count(0)
            if FAULT == 'cover':
                i -= 1
            need(i >= h, 'fewer zeros than hubs')
            need(sum(cover) <= two_nu, 'capacity')
            edges, right = 0, Fr(0)
            for a, c in zip(comp, cover):
                deg = len(adj[a])
                edges += deg
                need(c == 2 or deg <= (two_nu - 1 if c == 1 else nu), 'degree')
                f = nu / 2 if c == 2 else nu - Fr(deg, 2) if c == 1 else Fr(0)
                if FAULT == 'hub' and c == 2:
                    f = nu
                if FAULT == 'zero' and c == 0:
                    f = nu / 4
                right += nu - f
            need(Fr(edges, 2) <= right, 'the loss inequality fails')
            n += 1
    return '%d components' % n


# ------------------------------------------------ Lemma 4
def classes():
    n = 0
    top = {}

    def test(s, parts, k):
        nonlocal n
        for a, b in itertools.combinations(range(k), 2):
            if not any(p[a] == p[b] for p in parts):
                return
        big = max(p.count(c) for p in parts for c in p)
        bound = Fr(s * s, s + 1) - (Fr(1, 2) if FAULT == 'plane' else 0)
        need(k <= bound * big, 'too many points for %d relations' % s)
        top[s] = max(top.get(s, 0), Fr(k, big))
        n += 1

    def partitions(k):
        def rec(p):
            if len(p) == k:
                yield tuple(p)
                return
            for c in range(max(p, default=-1) + 2):
                yield from rec(p + [c])
        yield from rec([])

    for k in range(1, 6):
        ps = list(partitions(k))
        for s in (2, 3):
            if s == 3 and k > 4:
                continue
            for parts in itertools.product(ps, repeat=s):
                test(s, parts, k)
    # blow-ups of the affine planes of order 2 and 3
    for q in (2, 3):
        pts = list(itertools.product(range(q), repeat=2))
        parts = [tuple(x for x, y in pts)] + [tuple((y - c * x) % q for x, y in pts) for c in range(q)]
        test(q + 1, parts, q * q)
        test(q + 1, [tuple(c for c in p for _ in range(3)) for p in parts], 3 * q * q)
    need(top[3] == 2 and top[4] == 3, 'the planes were not reached')
    return '%d families, largest |A|/M: %s' % (n, ', '.join('s=%d: %s' % t for t in sorted(top.items())))


# ------------------------------------------------ words
def cube(w):
    return frozenset(itertools.product(*[('0', '1') if c == '*' else (c,) for c in w]))


def words():
    n = 0
    rng = random.Random(2)
    for r in range(0, 4):
        W = [''.join(w) for w in itertools.product('01*', repeat=r)]
        C = {w: cube(w) for w in W}
        for a in W:
            for b in W:
                sim = not any({x, y} == {'0', '1'} for x, y in zip(a, b))
                need(sim == bool(C[a] & C[b]), 'similar words')
                if a != b and a.count('*') == b.count('*') == 1:
                    need(len(C[a] & C[b]) <= 1, 'two edges of the cube')
        for _ in range(60):                               # the removal in Section 3
            D = frozenset(itertools.product('01', repeat=r))
            alive = set(W)
            while D:
                t = rng.choice([w for w in W if C[w] <= D])
                gone = {w for w in alive if C[w] & C[t]}
                alive -= gone
                D -= C[t]
                need(alive == {w for w in W if C[w] <= D}, 'the words that are left')
                n += 1
                if rng.random() < .3:
                    break
    for s in range(2, 40):
        for om in range(1, 40):
            c = s - HALF - (HALF if FAULT == 'weight' else 0)
            need(2 ** om * c >= s + om, 'words with stars, Theorem 2')
    for om in range(1, 40):
        need(2 ** (om + 1) >= 3 + om, 'words with stars, Theorem 1')
        need(om == 1 or Fr(11, 2) + om - 2 ** (om + 1) <= -HALF, 'big words')
    return '%d removals' % n


def edges():
    """The bound for d_e, and the sum over the edges of the cube, in Section 7."""
    rng = random.Random(3)
    n = 0
    for r in (1, 2, 3):
        W = [''.join(w) for w in itertools.product('01*', repeat=r)]
        C = {w: cube(w) for w in W}
        E = [w for w in W if w.count('*') == 1]
        P = [w for w in W if w.count('*') == 0]
        for _ in range(150):
            w = {t: Fr(rng.randint(0, 6), rng.randint(1, 4)) if rng.random() < .6 else Fr(0) for t in W}
            y = {u: sum((w[e] for e in E if C[u] <= C[e]), Fr(0)) for u in P}
            t = {u: sum((w[b] for b in W if b.count('*') > 1 and C[u] <= C[b]), Fr(0)) for u in P}
            left = Fr(0)
            for e in E:
                d = sum(w[b] for b in W if C[b] & C[e])
                low = sum(w[u] + y[u] + t[u] / 2 for u in P if C[u] <= C[e]) - w[e]
                if FAULT == 'twice':
                    low += w[e]
                need(d >= low, 'd_e')
                left += w[e] * (Fr(13, 2) - d)
            right = sum(y[u] * (Fr(13, 4) - w[u] - y[u] / 2 - t[u] / 2) for u in P)
            need(left <= right, 'sum over the edges')
            n += 1
    return '%d vectors' % n


# ------------------------------------------------ Section 7: the inequality at a point
def R(p, d):
    return 6 - Fr(13, 4) * d + p / 4 + d * d / 2 - p * p / 2


def points():
    top, n = None, 0
    rng = random.Random(4)
    pmax = Fr(8, 5) if FAULT == 'cap' else Fr(3, 2)
    a0 = Fr(7, 2) if FAULT == 'slope' else Fr(13, 4)

    def value(p, y, t):
        d = p + y + t
        phi = R(p, d) if d <= Fr(5, 2) else 0 if d <= 3 else p * (Fr(5, 2) - d)
        return 3 * p + phi + y * (a0 - p - y / 2 - t / 2)

    def test(p, y, t):
        nonlocal top, n
        if p + y + t <= 2:
            return
        f = value(p, y, t)
        need(f <= 6, 'more than 6 at %s %s %s' % (p, y, t))
        top = f if top is None else max(top, f)
        n += 1
    g = Fr(1, 20)
    for i in range(int(pmax / g) + 1):
        for j in range(0, 100):
            for k in range(0, 100, 3 if j % 5 else 1):
                test(i * g, j * g, k * g)
    for _ in range(20000):
        p = pmax * Fr(rng.randint(0, 1000), 1000)
        test(p, Fr(rng.randint(0, 5000), 1000), Fr(rng.randint(0, 3000), 1000) * rng.randint(0, 1))
    # identities (they are polynomials of degree 2 in each variable, so a grid is enough)
    for i in range(4):
        for j in range(4):
            p, d = Fr(i, 3), Fr(j)
            need(3 * p + R(p, d) + (d - p) * (Fr(13, 4) - p / 2 - d / 2) == 6, 'identity 1')
            need(3 * p + (3 - p) * (Fr(13, 4) - p / 2 - Fr(3, 2)) == Fr(21, 4) - p / 4 + p * p / 2, 'identity 2')
            y = d - p
            need(3 * p + p * (Fr(5, 2) - d) + y * (Fr(13, 4) - p / 2 - d / 2)
                 == Fr(11, 2) * p - p * p - 2 * p * y + Fr(13, 4) * y - y * y / 2, 'identity 3')
    return '%d points, largest value %s' % (n, top)


# ------------------------------------------------ Section 6: the numbers
def G(x, e):
    return (3 - x) * (1 + x / 4) + e * (x / 2 - Fr(5, 4)) + e * e / 4


def small():
    n = 0
    for i in range(0, 61):
        for j in range(0, 41):
            x, e = Fr(i, 20), Fr(j, 40)
            c = Fr(1, 2) if FAULT == 'identity' else Fr(1, 4)
            need(2 * R(x / 2, 2 + e / 2) == (HALF - e / 2) * x + G(x, e) + (c - Fr(1, 4)) * x, 'identity for R')
            need(G(x, e) >= (Fr(13, 16) if x <= Fr(5, 2) else 0), 'G')
            top = Fr(3, 8) if FAULT != 'end' else Fr(3, 2)
            if x <= 3 - e:
                left = min(top, x * (3 - x + e) / 4) if FAULT != 'end' else top
                need(left <= G(x, e), 'end of Lemma 5')
            n += 1
    return '%d pairs' % n


# ------------------------------------------------ Section 6.2: the Claim
def cells():
    """Random systems of cells around a zero point of colour 1.  A cell is a set of points of
    one side with the same three letters: H, Q, I in the component of the point, 2, 1, 0 (the
    values 1, 1/2, 0) in one other component.  We test xi <= 1+2a-eta if |Z| = 4+eta > 4."""
    val = dict(zip('HQI210', (2, 1, 0) * 2))
    inner = set('HQI')

    def meets(a, b):
        return (a in inner) == (b in inner) and val[a] + val[b] >= (1 if FAULT == 'adjacent' else 2)
    pool = []
    for word in map(''.join, itertools.product('HQI210', repeat=3)):
        if any(b in inner and meets(a, b) for a, b in zip(word, 'IQQ')):
            pool += ['Y' + word]
            if '2' in word or 'H' in word or sum(c in 'I0' for c in word) <= 1:
                pool += ['X' + word]
    ok = {(a, b): a[0] == b[0] == 'Y' or any(meets(a[i], b[i]) for i in (1, 2, 3)) for a in pool for b in pool}
    rng = random.Random(6)
    unit = 6                                         # nu = 6 points
    n, least = 0, 10 ** 9
    good = [t for t in pool if sum(val[c] for c in t[1:]) <= 3]
    for _ in range(25000):
        chosen = ['XIQQ']
        source = good if rng.random() < .8 else pool
        for t in rng.sample(source, min(len(source), 40)):
            if all(ok[t, u] for u in chosen):
                chosen.append(t)
        room = {(i, k): 2 * unit for i in range(3) for k in (0, 1)}
        w = dict.fromkeys(chosen, 0)
        gain = {t: 1 + (t[0] == 'X') - 2 * (t[1] == 'H' and t[2] not in 'HQ' and t[3] not in 'HQ')
                for t in chosen}

        def add(t, by):
            for i in range(3):
                room[i, t[i + 1] in inner] -= by * val[t[i + 1]]
            w[t] += by

        def fill(by_gain):
            order = sorted(chosen, key=lambda t: (-gain[t] if by_gain else 0,
                                                  sum(val[c] for c in t[1:]), rng.random()))
            for t in order:
                m = min([unit * 2] + [room[i, t[i + 1] in inner] // val[t[i + 1]]
                                      for i in range(3) if val[t[i + 1]]])
                if m > 0:
                    add(t, m if rng.random() < .8 else rng.randint(0, m))
        add('XIQQ', 1)
        for _ in range(6):
            fill(rng.random() < .7)
            z = sum(w.values())
            if z > 4 * unit:
                x = sum(c for t, c in w.items() if t[0] == 'X')
                a = sum(c for t, c in w.items() if t[1] == 'H' and t[2] not in 'HQ' and t[3] not in 'HQ')
                slack = unit + 2 * a - (z - 4 * unit) - x - (unit if FAULT == 'claim' else 0)
                need(slack >= 0, 'the Claim fails')
                n += 1
                least = min(least, slack)
            for t in rng.sample(chosen, max(1, len(chosen) // 3)):      # take some points away
                by = w[t] if t != 'XIQQ' else w[t] - 1
                add(t, -rng.randint(0, by))
    need(n > 50, 'too few systems with |Z| > 4 were found')
    return '%d systems with |Z| > 4 nu, least slack %s nu' % (n, Fr(least, unit))


# ------------------------------------------------ Theorems 1 and 2 for weighted systems
def capacity2(k, col, weight, colours):
    """Twice the largest fractional matching number of a component of one colour."""
    best = 0
    for c in colours:
        adj = [{b for b in range(k) if col[a][b] == c} for a in range(k)]
        for comp in components(k, adj):
            if any(adj[a] for a in comp):
                idx = {a: j for j, a in enumerate(comp)}
                v, _ = half_cover(len(comp), [{idx[b] for b in adj[a]} for a in comp], [weight[a] for a in comp])
                best = max(best, v)
    return best


def systems():
    """Every block of a weighted system stands for many points; the pairs inside a block have a
    colour too.  So |P| <= 2^r * 4 nu (s = 3) and |P| <= 2^r * 3 nu (s = 2) have to hold."""
    rng = random.Random(7)
    best = {}
    n = 0

    def climb(k, allowed, colours, score, steps):
        nonlocal n
        col = [[None] * k for _ in range(k)]
        for a in range(k):
            for b in range(a, k):
                col[a][b] = col[b][a] = rng.choice(allowed(a, b))
        w = [2] * k
        cur = score(col, w)
        for _ in range(steps):
            a, b = rng.randrange(k), rng.randrange(k)
            old, oldw = col[a][b], w[a]
            if rng.random() < .75:
                col[a][b] = col[b][a] = rng.choice(allowed(a, b))
            else:
                w[a] = max(1, w[a] + rng.choice((-1, 1)))
            new = score(col, w)
            n += 1
            if new >= cur:
                cur = new
            else:
                col[a][b] = col[b][a] = old
                w[a] = oldw
        return cur

    for s, r, k, runs, steps in ((2, 0, 3, 6, 150), (2, 1, 6, 6, 300), (3, 0, 4, 10, 200), (3, 1, 8, 8, 500)):
        target = (4 if s == 3 else 3) * 2 ** r - (HALF if FAULT == 'value' else 0)
        for run in range(runs):
            cl = ['*' if rng.random() < .15 else rng.choice('01') for _ in range(k)] if r else [''] * k
            even = ['e%d' % i for i in range(s)]

            def allowed(a, b):
                if r and {cl[a], cl[b]} == {'0', '1'}:
                    return [None]
                return even + (['odd'] if r and cl[a] == cl[b] == '*' else [])

            def score(col, w):
                return Fr(2 * sum(w), max(1, capacity2(k, col, w, even + ['odd'])))
            got = climb(k, allowed, even, score, steps)
            need(got <= target, 'a system with |P| = %s nu for s=%d r=%d' % (got, s, r))
            best[s, r] = max(best.get((s, r), 0), got)
    # Theorem H: not both |X| > 3 nu and |Z| > 4 nu
    hx = Fr(3) if FAULT != 'onehole' else Fr(5, 2)
    hz = Fr(4) if FAULT != 'onehole' else Fr(7, 2)
    top = Fr(-9)
    for run in range(12):
        k = rng.choice((4, 5, 6))
        nx = rng.randint(3, k)

        def allowed(a, b):
            return [None] if a >= nx and b >= nx else ['e0', 'e1', 'e2']

        def score(col, w):
            v = max(1, capacity2(k, col, w, ['e0', 'e1', 'e2']))
            return min(Fr(2 * sum(w[:nx]), v) - hx, Fr(2 * sum(w), v) - hz)
        got = climb(k, allowed, None, score, 250)
        need(got <= 0, 'Theorem H fails')
        top = max(top, got)
    return '%d steps; largest |P|/nu: %s; Theorem H: %s' % (
        n, ', '.join('s=%d r=%d: %s' % (s, r, v) for (s, r), v in sorted(best.items())), top)


# ------------------------------------------------ Section 2: the constants
def constants():
    """Inequalities between the constants, with sqrt(zeta) = 1/j for whole numbers j."""
    n = 0
    for s in range(2, 7):
        for r in range(0, 6):
            for B in (Fr(1), Fr(3), Fr((2 * s - 1) * 2 ** r)):
                for eps in (Fr(1), Fr(1, 10), Fr(1, 1000)):
                    phi = B + 1
                    lam = eps / (16 * phi ** 2)
                    m = max(10 * phi, 10 * (s + r) / lam ** 2)
                    m = m.numerator // m.denominator + 1
                    j = 1
                    while not (j * j >= 20 * m * m and j >= 20 * (r + s)
                               and 4 * phi / j <= eps / (24 * phi ** 2)):
                        j *= 2
                    if FAULT == 'sample':
                        j = 20 * (r + s) * 24 * int(phi ** 3 / eps + 1)
                    z = Fr(1, j * j)
                    kap = 4 * phi / j
                    if FAULT == 'kappa':
                        kap /= j
                    Del = Fr(1, 2 * (r + s))
                    chi = 2 * z / (Del - z)
                    need(z <= Del / 2 and chi <= Fr(1, 20) and chi <= 4 * z / Del, 'chi')
                    need(10 * chi * phi <= kap, 'the loss in (3)')
                    need(2 * z * m * m <= Fr(1, 10), 'bad pairs in the sample')
                    need(Fr(s + r) / (lam ** 2 * m) <= Fr(1, 10), 'Chebyshev')
                    rho = min(Fr(1, 250), z / (7 * (r + s)))
                    need((Fr(5, 2) * s + 2 * r) * rho * 2 / Fr(81, 100) <= z, 'deleted pairs')
                    need(1 - Fr(2, j) >= Fr(9, 10), 'kq >= 0.9N')
                    cap = (1 + kap) / ((1 - Fr(2, j)) * (B + 3 * eps / 4)) + lam
                    need(cap < 1 / (B + eps / 2), 'the capacity of the sample')
                    n += 1
    return '%d parameter sets' % n


# ------------------------------------------------ Section 1: the lower bounds
def mono_cycle(col, c, length):
    k = len(col)
    nb = [[b for b in range(k) if col[a][b] == c] for a in range(k)]

    def go(start, a, used, left):
        if left == 0:
            return start in nb[a]
        return any(b > start and not used >> b & 1 and go(start, b, used | 1 << b, left - 1) for b in nb[a])
    return any(go(a, a, 1 << a, length - 1) for a in range(k))


def lower():
    done = 0
    sizes = []
    for s, n, r in ((2, 2, 0), (2, 3, 0), (2, 2, 1), (3, 2, 0), (3, 3, 0), (3, 2, 1), (3, 2, 2),
                    (4, 2, 0), (4, 3, 0), (4, 2, 1), (5, 2, 0), (5, 2, 1)):
        b = n - 1 + (FAULT == 'part')
        part = [(i, side) for i in range(1, s) for side in 'ab' for _ in range(b)]

        def colour(x, y):
            (i, p), (j, q) = sorted((x, y))
            return s if i == j else i if p == q or FAULT == 'hubs' else j
        k = len(part)
        col = [[None if a == c else colour(part[a], part[c]) for c in range(k)] for a in range(k)]
        for odd in range(r):
            k = len(col)
            col = [[col[a % k][c % k] if a // k == c // k else 'odd%d' % odd for c in range(2 * k)]
                   for a in range(2 * k)]
        for c in range(1, s + 1):
            need(not mono_cycle(col, c, 2 * n), 'a cycle of length %d in an even colour' % (2 * n))
        for odd in range(r):
            for length in (3, 5):
                need(not mono_cycle(col, 'odd%d' % odd, length), 'an odd cycle')
        sizes.append(len(col))
        need(len(col) == 2 ** r * 2 * (s - 1) * (n - 1) or FAULT, 'number of points')
        done += 1
    return '%d colourings without forbidden cycles, up to %d points' % (done, max(sizes))


CHECKS = [('loss', loss), ('classes', classes), ('words', words), ('edges', edges),
          ('points', points), ('small', small), ('cells', cells), ('systems', systems),
          ('constants', constants), ('lower', lower)]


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
            print('%-10s %s' % (FAULT, 'caught by ' + got if got == target else 'NOT CAUGHT'), flush=True)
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
