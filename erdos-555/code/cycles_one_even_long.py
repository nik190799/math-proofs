#!/usr/bin/env python3
"""Checks for the page proof-cycles-one-even-long.md (standard library only).

    python3 cycles_one_even_long.py            run all checks (exit 0 if all pass)
    python3 cycles_one_even_long.py --fault X  plant fault X; the run must fail (exit 1)
    python3 cycles_one_even_long.py --faults   plant every fault in turn; exit 0 only if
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
    'pointcap': 'local', 'forget': 'local', 'strong': 'local',
    'square': 'split', 'half': 'split', 'root': 'reduction', 'load': 'reduction',
    'bound': 'search', 'nolight': 'search', 'loss': 'cases', 'cover': 'matching',
    'theta': 'extremal', 'detour': 'lengths', 'clique': 'lower', 'extra': 'lower',
}
HALF = Fr(1, 2)


class Failure(Exception):
    pass


def need(ok, text):
    if not ok:
        raise Failure(text)


def pos2(b):
    return b * b if b > 0 else 0 * b


# ------------------------------------------------ Lemma 2, inequalities (i)-(iii)
def psi(a, xw, edges):
    """(7): xw = value of the point, edges = values of the edges at the point."""
    S = sum(edges, Fr(0))
    return (2 * a * xw - xw * xw - 2 * xw * S + (3 * a - 1) * S / 2 - S * S
            + HALF * sum((z * z for z in edges), Fr(0)))


def local():
    rng = random.Random(1)
    cap = Fr(3, 5) if FAULT == 'pointcap' else HALF
    A = [Fr(5, 2), Fr(51, 20), Fr(13, 5), Fr(3), Fr(4), Fr(9), Fr(50)]
    if FAULT == 'pointcap':
        cap = Fr(3)
    n = 0
    least = {}

    def note(key, a, val):
        nonlocal n
        n += 1
        need(isinstance(val, Fr), 'not exact')
        need(val >= 0, '(%s) fails at a=%s: %s' % (key, a, val))
        if key not in least or val < least[key]:
            least[key] = val

    def check_i(a, y, edges):
        c = a - HALF
        S = sum(edges, Fr(0))
        ps = psi(a, y, edges)
        g = 1 if FAULT != 'forget' else Fr(3, 2)
        note('i', a, c * c - pos2(c - 2 * (y + S / 2)) * g - ps)

    def check_strong(a, y, x1, x2, e1, e2):
        c = a - HALF
        s1, s2 = sum(e1, Fr(0)), sum(e2, Fr(0))
        ps = psi(a, x1, [y] + e1) + psi(a, x2, [y] + e2)
        he = y + x1 + x2 + (s1 + s2) / 2
        note('ii', a, 2 * c * c - 2 * pos2(c - he) - ps)
        h1, h2 = x1 + s1 / 2 + y, x2 + s2 / 2 + y
        note('iii', a, 2 * c * c - pos2(c - 2 * h1) - pos2(c - 2 * h2) - ps)

    grid = [cap * Fr(k, 6) for k in range(7)]
    for a in A:
        for y in grid:
            for k in range(0, 9):
                for z in grid:
                    if FAULT == 'pointcap' or z <= HALF:
                        check_i(a, y, [z] * k)
        room = Fr(2) if FAULT == 'strong' else HALF
        parts = [q for q in itertools.product(range(5), repeat=4) if sum(q) <= 4]
        for k in range(13):
            y = HALF + (a / 2 - HALF) * Fr(k, 12)
            for q in parts:
                x1, x2, s1, s2 = (room * Fr(v, 4) for v in q)
                for m in (1, 3):
                    check_strong(a, y, x1, x2, [s1 / m] * m, [s2 / m] * m)
        for _ in range(1500):
            check_i(a, Fr(rng.randrange(101), 200),
                    [Fr(rng.randrange(101), 200) for _ in range(rng.randrange(6))])
            w = [rng.randrange(1, 50) for _ in range(7)]
            t = Fr(rng.randrange(101), 200) / sum(w)
            w = [v * t for v in w]
            y = HALF + (a / 2 - HALF) * Fr(rng.randrange(1, 101), 100)
            check_strong(a, y, w[0], w[1], w[2:4], w[4:6])

    # The closed forms in the proof. Each one is a polynomial of degree <= 2 in every
    # variable, so equality on a grid with 3 values per variable proves the identity.
    V = (Fr(0), Fr(1), Fr(3))
    for a, y, S in itertools.product(V, repeat=3):
        c = a - HALF
        up = 2 * a * y - y * y - 2 * y * S + (3 * a - 1) * S / 2 - S * S + S / 4
        h = y + S / 2
        need(4 * c * h - 4 * h * h - up == y * (2 * a - 2 - 3 * y - 2 * S)
             + S * (a / 2 - Fr(3, 4)), '(8)')
        T = c - 2 * y
        need(y * (2 * a - 2 - 3 * y - 2 * T) + T * (a / 2 - Fr(3, 4)) == y * y - y
             + (a - HALF - 2 * y) * (a / 2 - Fr(3, 4)), '(8) at the end')
        b = y + S
        need(up == -b * b + (3 * a / 2 - Fr(1, 4)) * b + (a / 2 + Fr(1, 4)) * y, '(i) b')
        G = (3 * a - 2) * y - y * y + a
        need(2 * c * c - 2 * (c - 2 * y) ** 2 - G == y * (5 * a - 2) - 7 * y * y - a, '(iii)')
        for P in V:
            up = (3 * a - 1) * y - y * y + P * (2 * a - 2 * y) + S * ((3 * a - 1) / 2 - 2 * y)
            h = y + P + S / 2
            need(4 * c * h - 2 * h * h - up == y * (a - 1 - y) + P * (2 * a - 2 - 2 * y)
                 + S * (a - 1) / 2 - 2 * (P + S / 2) ** 2, '(ii)')
    for a in V:
        c = a - HALF
        need(c * c - (3 * a / 2 - Fr(1, 4)) ** 2 / 4 - a / 4 - Fr(1, 8)
             == 7 * a * a / 16 - 17 * a / 16 + Fr(7, 64), '(i) end')
        G = (3 * a - 2) * a / 2 - a * a / 4 + a
        need(2 * c * c - G == 3 * a * a / 4 - 2 * a + HALF, '(iii) end')
    a = Fr(5, 2)
    need(7 * a * a / 16 - 17 * a / 16 + Fr(7, 64) == Fr(3, 16)
         and 3 * a * a / 4 - 2 * a + HALF == Fr(3, 16)
         and a * a / 4 - Fr(3, 2) == Fr(1, 16), 'values at a = 5/2')
    return '%d exact cases; least margins %s' % (
        n, ', '.join('(%s) %s' % (k, least[k]) for k in ('i', 'ii', 'iii')))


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
        self.sim = [set(l) for l in self.adj]

    def B(self, x):
        return sum(x[i] * sum(x[j] for j in self.adj[i]) for i in range(len(x)) if x[i])

    def H(self, x, th):
        return sum((2 * th + 2 + th * w) * v for w, v in zip(self.w, x)) - self.B(x)

    def F(self, x, th):
        return self.B(x) - sum((1 + th * w) * v for w, v in zip(self.w, x))


def random_light(W, rng, th, D):
    """A random exact light vector on D whose big words have disjoint cubes."""
    a = 1 + th
    x = [Fr(0)] * len(W.words)
    inside = [i for i in range(len(x)) if W.Q[i] <= D]
    strong = []
    for i in rng.sample(inside, len(inside)):
        if W.w[i] == 1 and rng.random() < .4 and not any(i in W.sim[e] for e in strong):
            strong.append(i)
    for i in inside:
        if W.w[i] == 0 or (W.w[i] == 1 and i not in strong):
            x[i] = Fr(rng.randrange(0, 21), 40) if rng.random() < .6 else Fr(0)
    for e in strong:
        x[e] = HALF + (a / 2 - HALF) * Fr(rng.randrange(1, 21), 20)
    for e in strong:
        nb = [i for i in W.adj[e] if W.w[i] <= 1 and i != e]
        t = sum(x[i] for i in nb)
        if t > HALF:
            for i in nb:
                x[i] = x[i] * HALF / t
    used = set()
    big = []
    for i in rng.sample(inside, len(inside)):
        if W.w[i] >= 2 and not (W.Q[i] & used) and rng.random() < .7:
            used |= W.Q[i]
            big.append(i)
            x[i] = Fr(rng.randrange(1, 60), 8)
    return x, strong, big


def split():
    """The splitting (7) and the terms of the big words, as exact identities."""
    rng = random.Random(2)
    n = 0
    for r in (1, 2, 3, 4):
        W = Words(r)
        for _ in range(400 if r < 4 else 60):
            th = Fr(rng.randrange(12, 60), 8)
            a = 1 + th
            D = frozenset(q for q in W.cube if rng.random() < .85)
            x, strong, big = random_light(W, rng, th, D)
            tot = Fr(0)
            for w in D:
                i = W.words.index(w)
                ed = [x[e] for e in W.adj[i] if W.w[e] == 1 and x[e]]
                tot += psi(a, x[i], ed)
                if FAULT == 'half':
                    tot += sum(ed) / 7
            for s in big:
                h = sum(x[i] for i in W.adj[s] if W.w[i] <= 1)
                lam = 2 * a + W.w[s] * (a - 1)
                tot += lam * x[s] - x[s] ** 2 - 2 * x[s] * h
                if FAULT == 'square':
                    tot += x[s] ** 2
            need(tot == W.H(x, th), 'splitting of H, r=%d' % r)
            # Step 0: moving weight between two big words is affine in the amount
            pair = [(i, j) for i in range(len(x)) for j in W.adj[i]
                    if i < j and W.w[i] > 1 and W.w[j] > 1]
            if pair:
                i, j = rng.choice(pair)
                val = []
                for t in (0, 1, 2):
                    y = list(x)
                    y[i] += t
                    y[j] -= t
                    val.append(W.H(y, th))
                need(val[0] + val[2] == 2 * val[1], 'Step 0 is affine')
            n += 1
    return '%d random vectors, r <= 4' % n


def reduction():
    """Steps 1 and 2 for the big words, with exact numbers."""
    rng = random.Random(3)
    n = 0
    for a in [Fr(5, 2), Fr(3), Fr(4), Fr(10), Fr(1000)]:
        c = a - HALF
        for w in range(2, 60):                     # (lam/2)^2 <= 2^w c^2
            lam = 2 * a + w * (a - 1) + (1 if FAULT == 'root' else 0)
            need((lam / 2) ** 2 <= 2 ** w * c * c, 'lambda_w at a=%s, w=%d' % (a, w))
        need((2 * a + 2 * (a - 1)) / 2 == 2 * c, 'equality for w=2')
    for r in (2, 3, 4):
        W = Words(r)
        for _ in range(700 if r < 4 else 100):
            th = Fr(rng.randrange(12, 60), 8)
            a, c = 1 + th, th + HALF
            D = frozenset(W.cube)
            x, strong, big = random_light(W, rng, th, D)
            total = Fr(0)
            for w in W.cube:
                i = W.words.index(w)
                total += psi(a, x[i], [x[e] for e in W.adj[i] if W.w[e] == 1])
            for s in big:
                om = W.w[s]
                load, val, done = Fr(0), Fr(0), set()
                for w in W.Q[s]:
                    if w in done:
                        continue
                    i = W.words.index(w)
                    S = sum((x[e] for e in W.adj[i] if W.w[e] == 1), Fr(0))
                    st = [e for e in strong if w in W.Q[e] and x[e] > HALF]
                    need(len(st) <= 1, 'two strong edges at a point')
                    if st and W.Q[st[0]] <= W.Q[s]:
                        e = st[0]
                        h = x[e]
                        for q in W.Q[e]:
                            k = W.words.index(q)
                            h += x[k] + (sum(x[f] for f in W.adj[k] if W.w[f] == 1) - x[e]) / 2
                            done.add(q)
                        size = 2
                    else:
                        h = x[i] + S / 2 + (x[st[0]] / 2 if st else 0)
                        done.add(w)
                        size = 1
                    if FAULT == 'load':
                        h *= 2
                    load += h
                    val += size * pos2(c - 2 * h / size)
                hs = sum(x[i] for i in W.adj[s] if W.w[i] <= 1)
                need(load <= hs, 'loads')
                lam = 2 * a + om * (a - 1)
                need(pos2(lam / 2 - hs) <= val, 'groups')
                total += val
                n += 1
            need(total <= c * c * len(D), 'sum of the three inequalities')
            need(W.H(x, th) <= total, 'H against its parts')
    return 'lambda_w for w < 60; %d big words, r <= 4' % n


# ------------------------------------------------ adversarial search for Lemma 2
def climb(W, rng, th, D, sweeps):
    """Coordinate and exchange ascent for H on light vectors with chosen strong edges."""
    a = 1 + th
    k = len(W.words)
    ins = [i for i in range(k) if W.Q[i] <= D]
    if not ins:
        return None
    strong = []
    dens = rng.random()
    if FAULT != 'nolight':
        for i in rng.sample(ins, len(ins)):
            if W.w[i] == 1 and rng.random() < dens and not any(i in W.sim[e] for e in strong):
                strong.append(i)
    cap = [0.0] * k
    for i in ins:
        cap[i] = 1e9 if W.w[i] > 1 else .5
        if FAULT == 'nolight' and W.w[i] <= 1:
            cap[i] = 3.0
    for e in strong:
        cap[e] = a / 2
    lim = [[e for e in strong if i != e and i in W.sim[e] and W.w[i] <= 1] for i in range(k)]
    x = [0.0] * k
    room = {e: .5 for e in strong}
    p = rng.random()
    for i in rng.sample(ins, len(ins)):
        if rng.random() < p:
            m = min([cap[i] if W.w[i] < 2 else 2 * a] + [room[e] for e in lim[i]])
            x[i] = m * rng.choice((1, rng.random()))
            for e in lim[i]:
                room[e] -= x[i]
    co = [2 * th + 2 + th * w for w in W.w]
    nb = [0.0] * k                                  # x[tau], tau included
    for i in ins:
        nb[i] = sum(x[j] for j in W.adj[i])

    def add(i, d):
        x[i] += d
        for j in W.adj[i]:
            nb[j] += d
        for e in lim[i]:
            room[e] -= d
    for _ in range(sweeps):
        move = 0
        for i in rng.sample(ins, len(ins)):
            t = (co[i] - 2 * nb[i]) / 2             # H changes by t'(2t) - t'^2
            t = max(-x[i], min([t, cap[i] - x[i]] + [room[e] for e in lim[i]]))
            if abs(t) > 1e-12:
                add(i, t)
                move += abs(t)
        for _ in range(len(ins)):
            i, j = rng.choice(ins), rng.choice(ins)
            if i == j:
                continue
            g = co[i] - co[j] - 2 * nb[i] + 2 * nb[j]
            lo = [x[j], cap[i] - x[i]] + [room[e] for e in lim[i] if e not in lim[j]]
            t = max(0, min(lo)) if j in W.sim[i] else max(0, min(lo + [g / 4]))
            if g > 1e-12 and t > 1e-12:
                add(i, t)
                add(j, -t)
                move += t
        if move < 1e-9:
            break
    # exact light vector near x
    y = [Fr(max(0.0, v)).limit_denominator(10 ** 6) for v in x]
    for i in ins:
        if W.w[i] < 2:
            y[i] = min(y[i], Fr(cap[i]))
    for e in strong:
        l = [i for i in W.adj[e] if i != e and W.w[i] <= 1]
        t = sum(y[i] for i in l)
        if t > HALF:
            for i in l:
                y[i] = y[i] / t / 2
    return y


def search():
    rng = random.Random(4)
    out = []
    for r, secs in ((1, 1.5), (2, 5), (3, 12)):
        W = Words(r)
        n, best = 0, None
        for th in itertools.cycle((Fr(3, 2), Fr(2), Fr(4))):
            if n % 3 == 0 and n >= 60 and secs <= 0:
                break
            t0 = time.process_time()
            D = frozenset(W.cube) if rng.random() < .5 else frozenset(
                q for q in W.cube if rng.random() < .75)
            y = climb(W, rng, float(th), D, 60)
            if y is not None:
                c = th + HALF
                if FAULT == 'bound':
                    c -= Fr(1, 100)
                gap = W.H(y, th) - c * c * len(D)
                need(gap <= 0, 'Lemma 2 fails, r=%d theta=%s: %s' % (
                    r, th, [(W.words[i], str(v)) for i, v in enumerate(y) if v]))
                best = gap if best is None or gap > best else best
            n += 1
            secs -= time.process_time() - t0
        out.append('r=%d: %d starts, max H-c^2|D| = %.2g' % (r, n, float(best)))
    # equality for one word of weight 2
    W = Words(2)
    x = [Fr(0)] * 9
    x[W.words.index((2, 2))] = Fr(4)
    need(W.H(x, Fr(3, 2)) == 16, 'equality case')
    return '; '.join(out)


# ------------------------------------------------ Section 3.4: the cases and their losses
def cases():
    rng = random.Random(5)
    n = hit = 0
    kap = Fr(1, 100)
    extra = 0 if FAULT != 'loss' else -9
    for _ in range(60000):
        th = 1 + Fr(rng.randrange(0, 13), 4)
        ca, cb = (1, th) if rng.random() < .5 else (th, 1)
        # t1+u1+(t2+u2)/2 = ca+kap, split at random (index 2 stands for 1/2)
        cutp = rng.randrange(0, 21)
        A1 = (ca + kap) * Fr(cutp, 20)
        A2 = 2 * (ca + kap - A1)
        t1 = A1 * Fr(rng.randrange(0, 11), 10)
        t2 = A2 * Fr(rng.randrange(0, 11), 10)
        u2 = A2 - t2
        u1 = A1 - t1
        q = Fr(rng.randrange(0, 40), 8)
        # largest t0 with min(t2,q)+min(t0,(t0+|t2-q|+u2)/2) <= cb+5kap
        rest = cb + 5 * kap - min(t2, q)
        if rest < 0:
            continue
        z = abs(t2 - q) + u2
        t0 = max(rest, 2 * rest - z)
        need(min(t0, (t0 + z) / 2) == rest, 'choice of t0')
        t, u = t1 + t2 + t0, u1 + u2 + q
        n += 1
        if t + 4 * kap > 1 + th + 10 * kap:
            hit += 1
            need(t + 4 * kap + u <= 1 + 2 * th + (15 + extra) * kap,
                 'three cases: theta=%s, t+u=%s' % (th, t + u))
    need(hit > 1000, 'too few cases')
    return '%d random splittings, %d with t large' % (n, hit)


# ------------------------------------------------ (Q2): half-integral duality
def matching():
    rng = random.Random(6)
    n = 0
    for _ in range(1500):
        k = rng.randrange(2, 9)
        p = rng.random()
        ed = [(i, j) for i in range(k) for j in range(i) if rng.random() < p]
        nb = [[] for _ in range(k)]
        for i, j in ed:
            nb[i].append(j)
            nb[j].append(i)
        mate = [-1] * k                             # mate of the minus copy

        def aug(i, seen):
            for j in nb[i]:
                if j not in seen:
                    seen.add(j)
                    if mate[j] < 0 or aug(mate[j], seen):
                        mate[j] = i
                        return True
            return False
        size = sum(aug(i, set()) for i in range(k))
        # Koenig: reach from the unmatched plus copies
        plus = {i for i in range(k) if i not in mate}
        minus = set()
        todo = list(plus)
        while todo:
            i = todo.pop()
            for j in nb[i]:
                if j not in minus:
                    minus.add(j)
                    if mate[j] >= 0 and mate[j] not in plus:
                        plus.add(mate[j])
                        todo.append(mate[j])
        cov = [Fr((i not in plus) + (i in minus), 2) for i in range(k)]
        if FAULT == 'cover':
            cov = [Fr(i not in plus) for i in range(k)]
        f = {(i, j): Fr((mate[j] == i) + (mate[i] == j), 2) for i, j in ed}
        need(all(cov[i] + cov[j] >= 1 for i, j in ed), 'cover')
        need(all(sum(v for e, v in f.items() if i in e) <= 1 for i in range(k)), 'matching')
        need(sum(f.values()) == sum(cov) == Fr(size, 2), 'duality')
        n += 1
    return '%d random graphs with at most 8 points' % n


# ------------------------------------------------ the four conditions at special vectors
def conditions(W, x, th):
    k = len(x)
    for m in range(1, 2 ** k if k <= 9 else 1):     # (F) for all sets of words
        y = [x[i] if m >> i & 1 else Fr(0) for i in range(k)]
        if W.F(y, th) > 0:
            return False
    for i in range(k):
        full = sum(x[j] for j in W.adj[i])
        if W.w[i] == 0 and x[i] > HALF and full > 1:
            return False
        if W.w[i] == 1 and x[i] > (1 + th) / 2 and full > th + HALF:
            return False
        if W.w[i] == 1 and x[i] > HALF and sum(
                x[j] for j in W.adj[i] if j != i and W.w[j] <= 1) > HALF:
            return False
    return True


def extremal():
    top = Fr(8, 5) if FAULT == 'theta' else Fr(3, 2)
    for r in (1, 2):
        W = Words(r)
        for th in (Fr(1), Fr(5, 4), Fr(7, 5), top):
            x = [Fr(1) if w == 0 else Fr(0) for w in W.w]
            need(conditions(W, x, th), 'x0 satisfies the conditions')
            # one word * in place of two points: allowed value theta+1/2
            y = list(x)
            e = next(i for i in range(len(x)) if W.w[i] == 1)
            for i in W.adj[e]:
                if W.w[i] == 0:
                    y[i] = Fr(0)
            y[e] = th + HALF
            need(conditions(W, y, th), 'edge vector satisfies the conditions')
            need(sum(y) <= 2 ** r and (sum(y) == 2 ** r) == (th == Fr(3, 2)),
                 'the border theta = 3/2')
    return 'x0 and the vector with one edge, r <= 2; equality only at theta = 3/2'


# ------------------------------------------------ (E3): lengths and room
def lengths():
    n = 0
    for r in range(1, 13):
        lo = 3 * 2 ** (r - 1)
        for l in list(range(lo, lo + 40)) + [10 ** 6 + 7]:
            for q in (range(1, 2 ** (r - 1) + 1) if r < 8 else (1, 2, 2 ** (r - 1))):
                d = 2 * l + (2 if FAULT != 'detour' else 3) - 6 * q
                need(d >= 2 and d % 2 == 0, 'd')
                need(2 + (2 * q - 1) + 2 * (2 * q - 1) + d == 2 * l + 1, 'length')
                need(d // 2 + 1 == l + 2 - 3 * q and d // 2 + 1 <= l - 1, 'side')
                need(1 + 4 * q + 2 * q - 1 == 6 * q <= 3 * 2 ** r, 'other points')
                n += 1
        nn = max(r * 2 ** (r + 9), 1000 * 4 ** r)
        need(Fr(3, 2) * nn + Fr(nn, 500) + 3 * 2 ** r < Fr(151, 100) * nn, 'room')
        need(2 ** (r + 1) < Fr(nn, r), 'used points')
    # constants of Sections 3.2 and 5
    for r in range(1, 40):
        need(Fr(4 * r + 5, 2) / Fr(46, 100) <= 8 * r + 10, 'pairs')
        need((r + Fr(5, 4)) / (3 * r + 4) <= Fr(1, 3), 'rho')
        need(Fr(8 * (r + 1), 400 * (r + 1) ** 2) <= Fr(1, 50), 'chi')
    need((1 - Fr(1, 1600)) * Fr(31, 32) >= Fr(96, 100) and Fr(96, 100) ** 2 / 2 >= Fr(46, 100), 'KM')
    return '%d triples (r,l,q)' % n


# ------------------------------------------------ constructions of Section 1
def has_cycle(adj, q):
    """Is there a cycle with exactly q edges? adj: list of bit masks."""
    n = len(adj)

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
    return any(go(s, s, (2 << s) - 1, q - 1) for s in range(n))


def construct(base, n, l, double):
    if base == 1:
        m = 2 * n - (1 if FAULT != 'clique' else 0)
        col = [[0] * m for _ in range(m)]
    else:
        k = 2 * l
        m = k + n - 1 + (1 if FAULT == 'extra' else 0)
        col = [[1 if i < k and j < k else 0 for j in range(m)] for i in range(m)]
    for c in double:
        m = len(col)
        col = [[col[i % m][j % m] if (i < m) == (j < m) else c for j in range(2 * m)]
               for i in range(2 * m)]
    return col


def lower():
    n_done = 0
    for r in (1, 2, 3):
        for n in ((2, 3, 4) if r < 3 else (2,)):
            for l in (range(1, 7) if r < 3 else (1, 2, 3)):
                for base in (1, 2):
                    col = construct(base, n, l, range(base, r + 1))
                    N = len(col)
                    if N > 24:
                        continue
                    if FAULT is None:
                        need(N == 2 ** (r - 1) * (4 * n - 2 if base == 1 else 2 * l + n - 1), 'size')
                    for c in range(r + 1):
                        adj = [sum(1 << j for j in range(N) if j != i and col[i][j] == c)
                               for i in range(N)]
                        q = 2 * n if c == 0 else 2 * l + 1
                        need(not has_comp_cycle(adj, q), 'cycle of colour %d in a construction' % c)
                    n_done += 1
    for n in range(2, 60):                          # comparison with r = 1, 2
        for l in range(1, 200):
            low = [2 ** (r - 1) * max(4 * n - 2, 2 * l + n - 1) + 1 for r in (1, 2)]
            need(low == [max(4 * n - 1, 2 * l + n), max(8 * n - 3, 2 * n + 2 * (2 * l + 1) - 3)],
                 'known values')
            need((low[0] == 2 * (2 * n - 1) + 1) == (2 * l < 3 * n), 'border 2l >= 3n')
    return '%d coloured graphs without forbidden cycles; known formulas for r = 1, 2' % n_done


def has_comp_cycle(adj, q):
    """has_cycle on each component; odd cycles in bipartite components are skipped."""
    n = len(adj)
    seen = 0
    for s in range(n):
        if seen >> s & 1:
            continue
        side = {s: 0}
        todo = [s]
        odd = False
        while todo:
            v = todo.pop()
            for w in range(n):
                if adj[v] >> w & 1:
                    if w not in side:
                        side[w] = 1 - side[v]
                        todo.append(w)
                    elif side[w] == side[v]:
                        odd = True
        pts = sorted(side)
        for v in pts:
            seen |= 1 << v
        if len(pts) < q or (q % 2 and not odd):
            continue
        idx = {v: i for i, v in enumerate(pts)}
        if has_cycle([sum(1 << idx[w] for w in pts if adj[v] >> w & 1) for v in pts], q):
            return True
    return False


CHECKS = [('local', local), ('split', split), ('reduction', reduction), ('search', search),
          ('cases', cases), ('matching', matching), ('extremal', extremal),
          ('lengths', lengths), ('lower', lower)]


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
