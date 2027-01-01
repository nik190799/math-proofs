#!/usr/bin/env python3
"""Tests for proof-cycles-every-length.md.

Each combinatorial step is tested on small graphs, and false versions are
tested too, which must be caught.  Standard library only, fixed seeds.
Integers and fractions are exact; only entropies use floating point, with a
margin of 1e-9.  The proof does not depend on this program.  Exit status 1 if
a test fails.
"""
import itertools
import random
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from math import comb, log2

EPS = 1e-9
failed = False


def report(name, count, bad, caught=None):
    """bad: violations of the true statement; caught: dict of false versions."""
    global failed
    ok = count > 0 and bad == 0 and all(v > 0 for v in (caught or {}).values())
    failed |= not ok
    extra = ''.join('; false version (%s) caught %d times' % kv for kv in (caught or {}).items())
    print('%-4s %s: %d cases, %d violations%s' % ('ok' if ok else 'FAIL', name, count, bad, extra), flush=True)


# ---------------------------------------------------------------- graphs
def ed(u, v):
    return (u, v) if u < v else (v, u)


def adjacency(E):
    A = defaultdict(set)
    for u, v in E:
        A[u].add(v)
        A[v].add(u)
    return A


def cycles_upto(E, top):
    """All cycles with at most top edges, as lists of edges."""
    A = adjacency(E)
    out = []
    for s in sorted(A):
        stack = [(s,)]
        while stack:
            p = stack.pop()
            for w in A[p[-1]]:
                if w == s and len(p) > 2 and p[1] < p[-1]:
                    out.append([ed(p[i], p[(i + 1) % len(p)]) for i in range(len(p))])
                elif w > s and w not in p and len(p) < top:
                    stack.append(p + (w,))
    return out


class Classes:
    """Smallest classes such that every given cycle lies in one class."""

    def __init__(self, E, cycles):
        self.p = {e: e for e in E}
        for c in cycles:
            for e in c[1:]:
                self.join(c[0], e)

    def find(self, e):
        while self.p[e] != e:
            e = self.p[e]
        return e

    def join(self, e, f):
        self.p[self.find(e)] = self.find(f)

    def table(self):
        return {e: self.find(e) for e in self.p}


def random_bipartite(rng, a, b, pr):
    return [(i, a + j) for i in range(a) for j in range(b) if rng.random() < pr]


def glued(rng):
    """Small complete bipartite graphs glued at points, and a few more edges."""
    E = set()
    side = [[0], [1]]
    new = 2
    for _ in range(rng.randint(2, 4)):
        parts = []
        for s, size in ((0, rng.randint(1, 3)), (1, rng.randint(1, 3))):
            part = []
            for _ in range(size):
                if rng.random() < 0.45:
                    part.append(rng.choice(side[s]))
                else:
                    part.append(new)
                    side[s].append(new)
                    new += 1
            parts.append(set(part))
        E |= {ed(u, v) for u in parts[0] for v in parts[1]}
    for _ in range(rng.randint(0, 3)):
        E.add(ed(rng.choice(side[0]), rng.choice(side[1])))
    return sorted(E)


def random_orientation(rng, E):
    """tail[e] is the point that e goes out of"""
    return {e: rng.choice(e) for e in E}


def outdegree(E, cls, tail):
    return max(Counter((tail[e], cls[e]) for e in E).values())


# ------------------------------------------------- Section 4.1: marking
def mark(E, cls, tail, delta, delete=True):
    """returns edges left, marks (w -> list of classes), cost of (i), cost of (ii)"""
    left = set(E)
    at = defaultdict(set)
    for e in E:
        for w in e:
            at[w].add(e)
    marks = defaultdict(list)
    cost = [0, 0]

    def remove(es, k):
        for e in list(es):
            left.discard(e)
            cost[k] += 1
            for w in e:
                at[w].discard(e)
    while True:
        low = next((w for w in at if 0 < len(at[w]) < delta), None)
        if low is not None:
            remove(at[low], 0)
            continue
        for w in at:
            cnt = Counter(cls[e] for e in at[w])
            K = next((K for K, c in cnt.items() if 2 * c > len(at[w]) and K not in marks[w]), None)
            if K is not None:
                marks[w].append(K)
                if delete:
                    remove([e for e in at[w] if cls[e] == K and tail[e] == w], 1)
                break
        else:
            return left, marks, cost


def marking_ok(E, left, marks, cost, cls, tail, delta, d, shift=2):
    """(H1)-(H3), the number of marks at each point (at most shift+log2(D/delta)), the cost"""
    at, deg = defaultdict(list), Counter()
    for e in left:
        for w in e:
            at[w].append(e)
    for e in E:
        deg.update(e)
    ok = True
    for w in deg:
        D = len(at[w])
        ok &= D == 0 or D >= delta
        ok &= all(2 * c <= D or K in marks[w] for K, c in Counter(cls[e] for e in at[w]).items())
        ok &= all(tail[e] != w for e in at[w] if cls[e] in marks[w])
        j = len(marks[w])
        ok &= j == 0 or Fr(2) ** (j - shift) * delta <= deg[w]
    return ok and cost[0] <= delta * len(deg) and cost[1] <= d * sum(map(len, marks.values()))


def test_marking():
    rng = random.Random(1)
    n = bad = c1 = c2 = 0
    for t in range(6000):
        if t % 2:
            E = random_bipartite(rng, rng.randint(3, 6), rng.randint(3, 6), 0.7)
        else:
            a, b = rng.randint(1, 3), rng.randint(6, 16)       # some points of large degree
            E = [(i, a + j) for i in range(a) for j in range(b)]
        if not E:
            continue
        k = rng.randint(1, 6)
        cls = {e: min(rng.randrange(k), rng.randrange(k)) for e in E}
        tail = random_orientation(rng, E)
        d = outdegree(E, cls, tail)
        delta = Fr(rng.choice((4, 5, 6, 8)), 2)
        res = mark(E, cls, tail, delta)
        n += 1
        bad += not marking_ok(E, *res, cls, tail, delta, d)
        c1 += not marking_ok(E, *mark(E, cls, tail, delta, False), cls, tail, delta, d)
        c2 += not marking_ok(E, *res, cls, tail, delta, d, 0)
    report('4.1, marking', n, bad, {'outgoing edges not deleted': c1, 'two marks fewer': c2})


# ------------------------------------------------- Lemma 2
def groups_of(blocks):
    g = sorted((list(b) for b in blocks), key=len)
    while len(g) >= 4:
        g = sorted([g[0] + g[1]] + g[2:], key=len)
    return g


def matrix(blocks):
    """blocks: lists of edges; returns dict (e,f) -> probability"""
    g = groups_of(blocks)
    D = sum(map(len, g))
    while len(g) < 3:
        g.append([])
    P = [Fr(len(x), D) for x in g]
    T = {}
    for a in range(3):
        for b in range(3):
            for e in g[a]:
                for f in g[b]:
                    T[e, f] = Fr(0) if a == b else (Fr(1, 2) - P[3 - a - b]) / (P[a] * P[b] * D)
    return T


def partitions(n, top):
    if n == 0:
        yield ()
    for k in range(min(n, top), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def test_matrix():
    n = bad = caught = 0
    for D in range(2, 12):
        for sizes in partitions(D, D // 2):
            it = iter(range(D))
            blocks = [list(itertools.islice(it, k)) for k in sizes]
            T = matrix(blocks)
            ok = all(v >= 0 for v in T.values()) and len(T) == D * D
            for e in range(D):
                ok &= sum(T[e, f] for f in range(D)) == 1 == sum(T[f, e] for f in range(D))
            ok &= all(T[e, f] == 0 for b in blocks for e in b for f in b)
            ent = sum(-float(v) * log2(v) for v in T.values() if v) / D
            n += 1
            bad += not (ok and ent >= log2(D / 2) - EPS)
            caught += ent < log2(D / 1.9) - EPS
    report('Lemma 2, matrix and entropy', n, bad, {'log2(D/1.9)': caught})


# ------------------------------------------------- Lemma 3
def good_walks(left, marks, cls, r):
    """walks with r edges; consecutive edges different, and if in one class then marked"""
    A = adjacency(left)
    out = defaultdict(list)

    def go(p):
        if len(p) == r + 1:
            out[p[0], p[-1]].append(tuple(p))
            return
        for w in A[p[-1]]:
            if len(p) > 1:
                if w == p[-2]:
                    continue
                K = cls[ed(p[-2], p[-1])]
                if cls[ed(p[-1], w)] == K and K not in marks[p[-1]]:
                    continue
            go(p + [w])
    for s in list(A):
        go([s])
    return out


def walks_ok(W, cls, r, d, exponent):
    for walks in W.values():
        if len(walks) > d ** exponent:
            return False
        if any(len(set(p)) <= r for p in walks):
            return False
        for p, q in itertools.combinations(walks[:12], 2):
            for i in range(r):
                if p[i] == q[i] and p[i + 1] != q[i + 1]:
                    if i + 2 > r or p[i + 2] != q[i + 2]:
                        return False
                    if len({cls[ed(x[j], x[j + 1])] for x in (p, q) for j in (i, i + 1)}) > 1:
                        return False
    return True


def test_walks():
    rng = random.Random(2)
    n = bad = pairs = sharp = 0
    c = Counter()
    for t in range(9000):
        r = rng.randint(2, 5)
        E = glued(rng) if t % 3 else random_bipartite(rng, 4, 5, 0.45)
        if not E or len(E) > 22:
            continue
        A, colour = adjacency(E), {}
        for s in A:
            todo = [] if s in colour else [s]
            colour.setdefault(s, 0)
            for u in todo:
                for w in A[u]:
                    if w not in colour:
                        colour[w] = 1 - colour[u]
                        todo.append(w)
        C = Classes(E, cycles_upto(E, 2 * r))
        if t % 2:                                      # coarser classes are allowed
            C.join(rng.choice(E), rng.choice(E))
        cls = C.table()
        # most classes are oriented from one side to the other, so that many edges can stay
        side = {K: rng.randrange(3) for K in cls.values()}
        black = {e: e[colour[e[0]]] for e in E}
        tail = {e: (black[e], sum(e) - black[e], rng.choice(e))[side[cls[e]]] for e in E}
        d = outdegree(E, cls, tail)
        # Lemma 3 uses only (H3): take random marks and delete the outgoing edges
        marks = defaultdict(set)
        for e in E:
            for w in e:
                if rng.random() < (0.9 if tail[e] != w else 0.1):
                    marks[w].add(cls[e])
        left = {e for e in E if cls[e] not in marks[tail[e]]}
        W = good_walks(left, marks, cls, r)
        if W:
            n += 1
            pairs += sum(len(w) > 1 for w in W.values())
            bad += not walks_ok(W, cls, r, d, r // 2)
            top = max(map(len, W.values()))
            sharp += d > 1 and top == d ** (r // 2)
            if r % 2 == 0:
                c['exponent (r-1)/2'] += top ** 2 > d ** (r - 1)
        W = good_walks(E, marks, cls, r)
        c['outgoing edges not deleted'] += not walks_ok(W, cls, r, d, r // 2)
        # single edges as classes although there are short cycles
        one = {e: e for e in E}
        c['short cycles not in one class'] += not walks_ok(good_walks(E, defaultdict(set), one, r), one, r, 1, r // 2)
    report('Lemma 3, good walks (%d pairs of ends with several walks, bound attained %d times)' % (pairs, sharp),
           n, bad, dict(c))


# ------------------------------------------------- (4.2) and Lemma 1
def plane(q):
    """points and lines of the projective plane over the field with q elements, q prime"""
    V = [v for v in itertools.product(range(q), repeat=3) if any(v) and v[next(i for i in range(3) if v[i])] == 1]
    return [(i, j) for i, x in enumerate(V) for j, y in enumerate(V) if sum(a * b for a, b in zip(x, y)) % q == 0], len(V)


def test_lemma1():
    n = bad = caught = 0
    for q, copies in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1)):
        base, v = plane(q)
        E = [(i, v + copies * j + c) for i, j in base for c in range(copies)]
        m = v + copies * v
        cls = {e: (e[1] - v) // copies if copies > 1 else e for e in E}
        r = 2                                          # cycles of length 4 lie in one class
        if any(len({cls[e] for e in c}) > 1 for c in cycles_upto(E, 4)):
            bad += 1
        for out_of_points in (True, False):
            tail = {e: e[0] if out_of_points else e[1] for e in E}
            d = outdegree(E, cls, tail)
            rho = Fr(len(E), m)
            tau = 2 / rho
            if tau >= 1:
                continue
            left, marks, cost = mark(E, cls, tail, tau * rho)
            nu = 2 + log2(1 + 2 / tau)
            n += 1
            bad += not marking_ok(E, left, marks, cost, cls, tail, tau * rho, d)
            bad += float((1 - tau) * rho) > d ** 0.5 * m ** (1 / r) + nu * d + EPS
            if not left:
                continue
            at = defaultdict(list)
            for e in left:
                for w in e:
                    at[w].append(e)
            T = {}
            for w, es in at.items():
                by = defaultdict(list)
                for e in es:
                    by[cls[e] if cls[e] not in marks[w] else e].append(e)
                T[w] = matrix(by.values())
            # the walk with r = 2 steps: edge e into w, then f; stationarity, and (4.2)
            for w in at:
                for f in at[w]:
                    bad += sum(T[w][e, f] for e in at[w]) != 1
            count = Counter()
            for w in at:
                for e in at[w]:
                    for f in at[w]:
                        if T[w][e, f]:
                            count[sum(e) - w, sum(f) - w] += 1
            mu, m1 = max(count.values()), len(at)
            mean = Fr(2 * len(left), m1)
            bad += mean * (mean / 2) ** (r - 1) > m1 * mu
            bad += mu > d ** (r // 2)
            caught += mean * mean ** (r - 1) > Fr(m1 * mu, 2)
    report('(4.2) and Lemma 1, copies of lines in projective planes', n, bad, {'right side of (4.2) smaller': caught})


# ------------------------------------------------- Lemma 5
def long_cycle_with_chord(E, least):
    A = adjacency(E)
    for s in sorted(A):
        stack = [(s,)]
        while stack:
            p = stack.pop()
            for w in A[p[-1]]:
                if w == s and len(p) >= least:
                    S = set(p)
                    if sum(len(A[x] & S) for x in p) > 2 * len(p):
                        return True
                elif w > s and w not in p:
                    stack.append(p + (w,))
    return False


def test_lemma5():
    rng = random.Random(4)
    n = bad = caught = tries = 0
    size = 3
    while n < 250 and tries < 60000:
        tries += 1
        a, b = rng.randint(3, 6), rng.randint(4, 8)
        E = random_bipartite(rng, a, b, rng.uniform(0.55, 0.95))
        A = adjacency(E)
        if any(len(A[a + j]) < 3 for j in range(b)):
            continue
        y = max((sum(A[a + j] <= set(S) for j in range(b)) for S in itertools.combinations(range(a), size - 1)), default=0)
        if min(len(A[i]) for i in range(a)) < y + size + 1:
            continue
        n += 1
        bad += not long_cycle_with_chord(E, 2 * size)
    # false version: no condition on S.  Here all points of U have their neighbours in a set S with 3 < 4 points.
    for b in range(5, 9):
        caught += not long_cycle_with_chord([(i, 3 + j) for i in range(3) for j in range(b)], 8)
    report('Lemma 5, n = 3', n, bad, {'no condition on the sets S': caught})
    # larger n with planted small sets: K(3,c) with c at most y, glued to a dense graph
    n = bad = 0
    for t in range(40):
        size, y = 4, rng.randint(0, 2)
        a, b = rng.randint(4, 5), y + size + 1 + rng.randint(0, 1)
        E = [(i, a + j) for i in range(a) for j in range(b)]
        E += [(i, a + b + j) for i in range(3) for j in range(y)]
        n += 1
        bad += not long_cycle_with_chord(E, 2 * size)
    report('Lemma 5, n = 4, planted', n, bad)


# ------------------------------------------------- Section 6
def squares(E):
    return [set(c) for c in cycles_upto(E, 4) if len(c) == 4]


def deletion(rng, E, b, late=False):
    """Delete edges e for which some Z(e) of at most b points meets every C_4 through e.
    late=True: Z(e) is good only for the graph without one further edge (false version)."""
    cur, Z, order = set(E), {}, []
    pts = sorted({x for e in E for x in e})
    sq = squares(E)
    while True:
        todo = sorted(cur)
        rng.shuffle(todo)
        for e in todo:
            gone = rng.choice(todo) if late else None
            mem = [{x for f in c for x in f} for c in sq if e in c and c <= cur and gone not in c]
            found = None
            for k in range(b + 1):
                cand = [S for S in itertools.combinations([x for x in pts if x not in e], k)
                        if all(set(S) & M for M in mem)]
                if cand:
                    found = set(rng.choice(cand))
                    break
            if found is not None:
                if len(found) < b:                     # Z(e) may be larger than needed
                    rest = [x for x in pts if x not in e and x not in found]
                    found |= set(rng.sample(rest, min(len(rest), b - len(found))))
                cur.discard(e)
                Z[e] = found
                order.append(e)
                break
        else:
            return order, Z


def test_sampling():
    rng = random.Random(5)
    n = bad = count_cases = count_bad = 0
    c = Counter()
    for t in range(260):
        a, b = rng.randint(2, 4), rng.randint(3, 5)
        E = random_bipartite(rng, a, b, 0.85)
        pts = list(range(a + b))
        sq = squares(E)

        def sampled_square(Y, Z):
            """is there a set of picked points for which the sample of Y contains a C_4?"""
            for c4 in sq:
                if c4 <= set(Y):
                    need = {x for f in c4 for x in f}
                    if not any(Z[f] & need for f in c4):   # picking exactly these points is best
                        return True
            return False
        for size in (1, 2):
            order, Z = deletion(rng, E, size)
            n += 1
            bad += sampled_square(order, Z)
            c['Z(e) ignored'] += sampled_square(order, {e: set() for e in order})
            order, Z = deletion(rng, E, size, True)
            c['Z(e) for a later graph'] += sampled_square(order, Z)
        # part (a) of Lemma 6, all sets of picked points, b = 1, probability 1/2
        order, Z = deletion(rng, E, 1)
        S = range(a)
        total = Fr(0)
        for pick in itertools.product((0, 1), repeat=len(pts)):
            P = {x for x in pts if pick[x]}
            A = adjacency([e for e in order if e[0] in P and e[1] in P and not Z[e] & P])
            trip = sum(comb(len(A[u]), 2) for u in range(a, a + b) if u in A)
            count_bad += trip > comb(len(P & set(S)), 2)
            total += Fr(trip, 2 ** len(pts))
        low = Fr(0)
        for u in range(a, a + b):
            nb = [e for e in order if e[1] == u]
            good = [(e, f) for e, f in itertools.combinations(nb, 2) if f[0] not in Z[e] and e[0] not in Z[f]]
            count_bad += len(good) < comb(len(nb), 2) - len(nb)
            low += len(good) * Fr(1, 2 ** 3) * Fr(1, 2 ** 2)
        count_cases += 1
        count_bad += not low <= total <= Fr(1, 4) * Fr(a * a, 2)
    report('(6.1), sampling', n, bad, dict(c))
    report('Lemma 6 (a), counting of pairs with b = 1', count_cases, count_bad)
    n = bad = caught = 0
    for v in range(1, 7):
        allE = list(itertools.combinations(range(v), 2))
        for _ in range(300):
            rng.shuffle(allE)
            A = defaultdict(set)
            m = 0
            for x, y in allE:                          # greedy: no two points with two common neighbours
                if all(len(A[y] & A[z]) == 0 for z in A[x] if z != y) and \
                   all(len(A[x] & A[z]) == 0 for z in A[y] if z != x):
                    A[x].add(y)
                    A[y].add(x)
                    m += 1
            n += 1
            bad += m * m > v ** 3
            caught += 4 * m * m > v ** 3
    report('graphs without C_4 have at most v^(3/2) edges', n, bad, {'half as many': caught})


# ------------------------------------------------- Lemma 7
def test_lengthening():
    """Sums of the numbers that gadgets can add: 2, 38, 40 and one even number from p to 2p+36."""
    rng = random.Random(6)
    n = bad = caught = 0
    for p in (2, 4, 6):
        g = p + 40
        target = 1500 + 2 * rng.randint(0, 20)
        extra = target // p + 1
        for _ in range(6):
            third = [rng.randrange(p, 2 * p + 37, 2) for _ in range(g + 399 + extra)]
            for with2 in (True, False):
                got = 1                                # bit i set: the number i can be added
                for t in third:
                    new = got | got << 38 | got << 40 | got << t
                    got = (new | got << 2 if with2 else new) & ((1 << target + 1) - 1)
                miss = [x for x in range(2, target + 1, 2) if not got >> x & 1]
                if with2:
                    n += 1
                    bad += bool(miss)
                else:
                    bad += any(x >= 800 for x in miss)
                    caught += bool(miss)
    report('Lemma 7, lengthening', n, bad, {'no cycles of length 4': caught})
    n = bad = 0
    for _ in range(700):
        E = random_bipartite(rng, 5, 5, 0.42)
        cyc = [frozenset(c) for c in cycles_upto(E, 10)]
        if len(cyc) < 2 or len(cyc) > 400:
            continue
        for _ in range(10):
            G1, G2 = rng.choice(cyc), rng.choice(cyc)
            if not G1 & G2:
                continue
            f = rng.choice(sorted(G1 & G2))
            e = rng.choice(sorted(G1))
            h = rng.choice(sorted(G2))
            if e in (f, h):
                continue
            n += 1
            bad += not any(e in c and h in c and len(c) < len(G1) + len(G2) for c in cyc)
    report('Lemma 7, the step with Gamma_2', n, bad)


# ------------------------------------------------- numbers
def test_numbers():
    b = 10 ** 6
    checks = [
        32 * b * b - 4 * b - 8 * b * b >= 16 * b * b,
        8 * b * (8 * b - 1) // 2 == 32 * b * b - 4 * b,
        Fr(1, 2) <= 1 - b * Fr(1, 2 * b),
        Fr(128, 15) <= 9,
        17 ** 10000 < 2 ** 40875,                      # log2(17) < 4.0875
        9 ** 10 < 2 ** 32,                             # log2(9) < 3.2
        Fr(16, 7) < Fr('2.2858'),
        Fr(16, 7) * Fr('6.0875') < Fr('13.915'),
        Fr('12.915') < Fr('2.63') * Fr('4.92'),
        Fr('2.2858') + Fr('2.63') < Fr('4.92'),
        Fr('4.92') < 5,
        all(n <= 2 ** (n - 1) for n in range(2, 200)),      # n^(1/(n-1)) <= 2
        all(n * n + n + 1 <= 3 * n * n for n in range(1, 200)),
        Fr(6 * 10 ** 8, 3 * 10 ** 8) == 2,             # gamma c_4 / 3
    ]
    report('numbers in Sections 6 to 8', len(checks), checks.count(False))


if __name__ == '__main__':
    for t in (test_marking, test_matrix, test_walks, test_lemma1, test_lemma5, test_sampling, test_lengthening,
              test_numbers):
        t()
    print('FAILED' if failed else 'ALL TESTS PASSED')
    sys.exit(1 if failed else 0)
