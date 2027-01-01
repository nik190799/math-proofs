#!/usr/bin/env python3
"""Checks for proof-cycles-short-lower.md.

Python 3, standard library only, deterministic, exact arithmetic (floating
point only where a value is printed).  Exit code 0: every check passed and
every planted error was found.  Exit code 1: something failed.

The proofs in the text do not depend on this program.  It builds small cases
of the graphs and colourings, looks at EVERY colour class of the coloured
complete graphs, and searches it exhaustively for a cycle of length exactly 2n.
"""
import random
import sys
from fractions import Fraction
from itertools import product

FAIL = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text, flush=True)
    if not ok:
        FAIL.append(text)


# ---------------------------------------------------------------- fields
class Field:
    """F_q with elements 0..q-1 (base-p digits = polynomial coefficients)."""

    def __init__(self, q):
        p = 2
        while q % p:
            p += 1
        e, t = 0, q
        while t > 1:
            t //= p
            e += 1
        self.q, self.p = q, p

        def dig(x):
            return [x // p ** i % p for i in range(e)]

        def und(v):
            return sum(c * p ** i for i, c in enumerate(v))
        self.add = [[und([(a + b) % p for a, b in zip(dig(x), dig(y))])
                     for y in range(q)] for x in range(q)]
        self.neg = [row.index(0) for row in self.add]
        for f in range(q):              # modulus X^e + f(X), first one that works
            fd = dig(f)

            def mul(x, y):
                z = [0] * (2 * e)
                for i, a in enumerate(dig(x)):
                    for j, b in enumerate(dig(y)):
                        z[i + j] = (z[i + j] + a * b) % p
                for i in range(2 * e - 1, e - 1, -1):
                    c, z[i] = z[i], 0
                    for j in range(e):
                        z[i - e + j] = (z[i - e + j] - c * fd[j]) % p
                return und(z[:e])
            self.mul = [[mul(x, y) for y in range(q)] for x in range(q)]
            if all(self.mul[x][y] for x in range(1, q) for y in range(1, q)):
                break
        else:
            raise ValueError(q)

    def power(self, x, k):
        r = 1
        for _ in range(k):
            r = self.mul[r][x]
        return r


# ---------------------------------------------------------------- groups
class Group:
    """2x2 matrices, entries truncated power series of length m = r+1.

    kind 'K': Section 3 (q a power of 2, central subgroup with the scalars)
    kind 'E': Section 4 (any prime power q)
    kind 'Q': Section 5 (coefficients in F_{q^2}, rule  w c = c^q w)
    A matrix is a tuple of 4m field elements.  Elements of the quotient by H
    are represented by the least element of their coset.
    """

    def __init__(self, kind, q, n, r=None, extra=None):
        self.kind, self.q, self.n = kind, q, n
        F = self.F = Field(q * q if kind == 'Q' else q)
        r = self.r = n // 2 if r is None else r
        m = self.m = r + 1
        self.b = F.q                                  # points on a line
        sub = [c for c in range(F.q) if F.power(c, q) == c]   # F_q
        self.sub = sub
        self.bar = [F.power(c, q) for c in range(F.q)]
        one = [0] * (4 * m)
        one[0] = one[3 * m] = 1
        self.one = tuple(one)
        self.U = []
        for y in sub:
            N = (y, 1, F.neg[F.mul[y][y]], F.neg[y])
            u = []
            for c in range(F.q):
                g = one[:]
                for i in range(4):
                    g[i * m + 1] = F.mul[c][N[i]]
                u.append(tuple(g))
            self.U.append(u)
        H = [self.one]
        gens = []
        if n % 2 == 0:
            gens.append([(1, r, c, False) for c in
                         (sub if kind == 'Q' and r % 2 == 0 else range(F.q))])
        if kind == 'K':
            for j in range(1, r + 1):
                if (3 * j > n and 2 * j < n) or j == extra:
                    gens.append([(0, j, c, True) for c in range(F.q)])
        for family in gens:
            new = []
            for pos, j, c, scalar in family:
                g = one[:]
                g[pos * m + j] = c
                if scalar:
                    g[3 * m + j] = c
                new += [self.mul(h, tuple(g)) for h in H]
            H = new
        self.H = H
        assert len(set(H)) == len(H)

    def mul(self, x, y):
        m, add, mu, twist = self.m, self.F.add, self.F.mul, self.kind == 'Q'
        z = [0] * (4 * m)
        for i in (0, 1):
            for k in (0, 1):
                for a in range(m):
                    u = x[(2 * i + k) * m + a]
                    if not u:
                        continue
                    row = mu[u]
                    for j in (0, 1):
                        for c in range(m - a):
                            v = y[(2 * k + j) * m + c]
                            if v:
                                if twist and a & 1:
                                    v = self.bar[v]
                                w = (2 * i + j) * m + a + c
                                z[w] = add[z[w]][row[v]]
        return tuple(z)

    def canon(self, x):
        return x if len(self.H) == 1 else min(self.mul(x, h) for h in self.H)

    def structure_ok(self):
        HS = set(self.H)
        ok = all(self.mul(a, b) in HS for a in self.H for b in self.H)
        for u in self.U:
            US = set(u)
            ok &= len(US) == self.b and len(US & HS) == 1
            ok &= all(self.mul(a, b) in US for a in u for b in u)
            ok &= all(self.mul(a, h) == self.mul(h, a) for a in u for h in self.H)
        return ok

    def component(self):
        """points that can be reached from 1"""
        pts = [self.one if len(self.H) == 1 else self.canon(self.one)]
        seen = set(pts)
        for g in pts:
            for u in self.U:
                for h in u:
                    x = self.canon(self.mul(g, h))
                    if x not in seen:
                        seen.add(x)
                        pts.append(x)
        return pts


class System:
    """maps F_1..F_a from x points to Z_M"""

    def __init__(self, group, points, copies=1):
        idx = {g: i for i, g in enumerate(points)}
        x = len(points)
        M = x // group.b
        maps = []
        for u in group.U:
            f, line = [-1] * x, 0
            for i in range(x):
                if f[i] < 0:
                    for h in u:
                        j = idx[group.canon(group.mul(points[i], h))]
                        assert f[j] < 0
                        f[j] = line
                    line += 1
            assert line == M
            maps.append([v + t * M for t in range(copies) for v in f])
        self.a, self.x, self.M, self.maps = group.q, x * copies, M * copies, maps

    def split(self, s):
        """colours 0..M-1 of K_{x, aMs}: rows = points, columns = lines"""
        M = self.M
        return [[(k - f[p]) % M for _ in range(s) for f in self.maps
                 for k in range(M)] for p in range(self.x)]

    def graph(self, s):
        """incidence graph, every line taken s times"""
        adj = [[] for _ in range(self.x + self.a * self.M * s)]
        for i, f in enumerate(self.maps):
            for p, k in enumerate(f):
                for c in range(s):
                    l = self.x + (c * self.a + i) * self.M + k
                    adj[p].append(l)
                    adj[l].append(p)
        return adj


# ---------------------------------------------------------------- search
def cycle(adj, half, starts=None):
    """a cycle of length exactly 2*half, or None.  With starts=None all
    vertices are tried, each as the least vertex of the cycle (exhaustive)."""
    everything = starts is None
    for v in (range(len(adj)) if everything else starts):
        ends = {}
        path = [v]
        found = []

        def go(x, left):
            if not left:
                mine = tuple(path[1:-1])
                lst = ends.setdefault(x, [])
                s = set(mine)
                for o in lst:
                    if s.isdisjoint(o):
                        found.append([v] + list(mine) + [x] + list(o[::-1]))
                        return True
                lst.append(mine)
                return False
            for y in adj[x]:
                if (everything and y < v) or y in path:
                    continue
                path.append(y)
                hit = go(y, left - 1)
                path.pop()
                if hit:
                    return True
            return False
        if len(adj[v]) > 1 and go(v, half):
            c = found[0]
            assert len(set(c)) == 2 * half
            assert all(c[i] in adj[c[i - 1]] for i in range(2 * half))
            return c
    return None


class Around(dict):
    """adjacency of the whole graph, computed when needed"""

    def __init__(self, group):
        super().__init__()
        self.g = group

    def __missing__(self, v):
        g = self.g
        if v[0] == 'p':
            out = [('l', y, min(g.canon(g.mul(v[1], h)) for h in u))
                   for y, u in enumerate(g.U)]
        else:
            out = [('p', g.canon(g.mul(v[2], h))) for h in g.U[v[1]]]
        self[v] = out
        return out


def through_one(group, half):
    """The group acts transitively on the points by left multiplication, so a
    cycle exists if and only if one passes through the point 1."""
    return cycle(Around(group), half, [('p', group.canon(group.one))])


# ---------------------------------------------------------------- colourings
def factorise(g):
    """g even: g-1 perfect matchings of K_g"""
    return [[(g - 1, i)] + [((i + j) % (g - 1), (i - j) % (g - 1))
                            for j in range(1, g // 2)] for i in range(g - 1)]


def rounds(g, cross, M, inner, ninner):
    """Lemma 3: g groups of m points"""
    m = len(inner)
    col = [[None] * (g * m) for _ in range(g * m)]
    for a in range(g):
        for i in range(m):
            col[a * m + i][a * m:a * m + m] = inner[i]
    for t, matching in enumerate(factorise(g)):
        for a, b in matching:
            for i in range(m):
                for j in range(m):
                    c = ninner + t * M + cross[i][j]
                    col[a * m + i][b * m + j] = col[b * m + j][a * m + i] = c
    return col, ninner + (g - 1) * M


def stars(g, cross, C, inner, ninner):
    """Lemma 4: cross colours K_{h,(g-1)h} with C colours, inner K_{2h}"""
    h = len(cross)
    col = [[None] * (2 * g * h) for _ in range(2 * g * h)]
    for a in range(g):
        for i in range(2 * h):
            col[2 * a * h + i][2 * a * h:2 * a * h + 2 * h] = inner[i]
    for a in range(g):
        for half in (0, 1):
            others = [(b, half if b > a else 1 - half) for b in range(g) if b != a]
            for k, (b, hb) in enumerate(others):
                for i in range(h):
                    for j in range(h):
                        u = (2 * a + half) * h + i
                        v = (2 * b + hb) * h + j
                        assert col[u][v] is None
                        col[u][v] = col[v][u] = ninner + a * C + cross[i][k * h + j]
    return col, ninner + g * C


def trivial(N):
    """K_N, N even, N-1 colours"""
    return rounds(N, [[0]], 1, [[None]], 0)


def bad_class(col, ncol, half):
    """None if every pair has one colour and no class has a cycle C_{2 half}"""
    N = len(col)
    classes = [{} for _ in range(ncol)]
    for u in range(N):
        for v in range(u):
            c = col[u][v]
            if c is None or c != col[v][u]:
                return 'pair without a colour'
            classes[c].setdefault(u, []).append(v)
            classes[c].setdefault(v, []).append(u)
    for c, d in enumerate(classes):
        names = {v: i for i, v in enumerate(sorted(d))}
        if cycle([[names[w] for w in d[v]] for v in sorted(d)], half):
            return c
    return None


# ---------------------------------------------------------------- the checks
def d_of(n):
    return 2 * (n // 2) + n // 3


def D_of(n):
    return 3 * (n // 2) - (1 if n % 2 == 0 else 0)


def e_of(n):
    r = n // 2
    return 5 * r - 1 if n % 2 == 0 else 5 * r + r % 2


def check_K():
    print("-- Theorem 1, graphs with q a power of 2")
    for n, q in ((3, 2), (3, 4), (4, 2), (5, 2), (6, 2), (7, 2)):
        d = d_of(n)
        col, k = trivial(2 ** d)
        Q = 2
        while True:
            G = Group('K', Q, n)
            pts = G.component()
            t = Q ** d // len(pts)
            S = System(G, pts, t)
            if (S.x, S.M) != (Q ** d, Q ** (d - 1)):
                check(False, f"size of the graph n={n} q={Q}")
                return
            if Q == q:
                break
            col, k = rounds(2 ** d, S.split(1), S.M, col, k)
            Q *= 2
        want = (2 ** d - 1) * (q ** (d - 1) - 1) // (2 ** (d - 1) - 1)
        check(k == want and len(col) == q ** d, f"K_{len(col)} has {k} colours as in (2.1)")
        col, k = rounds(2, S.split(1), S.M, col, k)
        check(G.structure_ok() and bad_class(col, k, n) is None,
              f"n={n}, q={q}: K_{len(col)} in {k} colours, every class without C_{2*n}")
    for n, q in ((4, 4), (5, 4)):
        G = Group('K', q, n)
        pts = G.component()
        check(cycle(System(G, pts).graph(1), n) is None,
              f"n={n}, q={q}: {len(pts)} points in a component, no C_{2*n}")
    for n, q in ((6, 4), (7, 4), (8, 4), (5, 8)):
        check(through_one(Group('K', q, n), n) is None,
              f"n={n}, q={q}: no C_{2*n} (search through one point)")
    G = Group('K', 4, 7)
    check(through_one(G, 6) is not None, "n=7, q=4: there is a C_12, as the text says")


def check_E():
    print("-- Theorem 1(c), the smaller subgroup, lines taken n-1 times")
    G = Group('E', 3, 3)
    pts = G.component()
    for t in (1, 2):
        S = System(G, pts, t)
        inner, c0 = trivial(28)
        inner = [row[:27] for row in inner[:27]]
        inner, c0 = rounds(2 * t, System(G, pts).split(1), 9, inner, c0)
        col, k = stars(3, S.split(2), S.M, inner, c0)
        check(k == (3 * t + 2 * t - 1) * 9 + 27 and bad_class(col, k, 3) is None,
              f"n=3, q=3, {t} disjoint copies: K_{len(col)} in {k} colours, no C_6")
    check(cycle(S.graph(3), 3) is not None, "planted: 3 copies of a line, C_6 found")
    for n, q, s in ((4, 2, 3), (4, 3, 3), (5, 2, 4)):
        G = Group('E', q, n)
        g = System(G, G.component()).graph(s)
        check(G.structure_ok() and cycle(g, n) is None,
              f"n={n}, q={q}, {s} copies of every line: no C_{2*n}")
    for n, q in ((4, 5), (5, 4), (6, 3)):
        G = Around(Group('E', q, n))
        one = [('p', G.g.canon(G.g.one))]
        check(all(cycle(G, j, one) is None for j in range(2, n + 1)),
              f"n={n}, q={q}: no cycle of length <= {2*n} (through one point)")


def check_Q():
    print("-- Theorem 2, degrees q and q^2")
    for n in (3, 4):
        G = Group('Q', 2, n)
        pts = G.component()
        e = e_of(n)
        t = 2 ** e // len(pts)
        S = System(G, pts, t)
        check(G.structure_ok() and S.x == 2 ** e and S.M == 2 ** (e - 2),
              f"n={n}, q=2: {t} x {len(pts)} = 2^{e} points")
        cross = S.split(2)
        m = 2 ** e                       # m_2 = s q^(e-1) with s = 2
        if n == 3:
            inner, c0 = trivial(m)
            check(4 * c0 <= 17 * S.M, f"f({m}) <= 4.25 M")
            col, k = rounds(2, cross, S.M, inner, c0)
            check(bad_class(col, k, n) is None,
                  f"n={n}, q=2, 2 copies: K_{2*m} in {k} colours, every class without C_{2*n}")
            save = (col, k)
        else:
            # the classes of K_{512,512}, all of them
            ok = True
            for c in range(S.M):
                adj = [[] for _ in range(2 * m)]
                for p in range(m):
                    row = cross[p]
                    j = row.index(c)
                    while True:
                        adj[p].append(m + j)
                        adj[m + j].append(p)
                        try:
                            j = row.index(c, j + 1)
                        except ValueError:
                            break
                ok &= cycle(adj, n) is None
            check(ok, f"n={n}, q=2, 2 copies: K_{{{m},{m}}} in {S.M} colours, "
                      f"every class without C_{2*n}")
    for n, q in ((3, 3), (4, 3), (5, 3), (3, 4)):
        G = Around(Group('Q', q, n))
        one = [('p', G.g.canon(G.g.one))]
        check(all(cycle(G, j, one) is None for j in range(2, n + 1)),
              f"n={n}, q={q}: no cycle of length <= {2*n} (through one point)")
    return save


def check_words():
    """degrees used in the proof of Theorem 2, for random words"""
    print("-- Theorem 2, the 4x4 matrices")
    rng = random.Random(1)
    ok = True
    for q in (2, 3, 4):
        F = Field(q * q)
        bar = [F.power(c, q) for c in range(F.q)]
        sub = [c for c in range(F.q) if bar[c] == c]

        def padd(a, b):
            if len(a) < len(b):
                a, b = b, a
            return [F.add[x][b[i]] if i < len(b) else x for i, x in enumerate(a)]

        def pmul(a, b):
            z = [0] * (len(a) + len(b) - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    z[i + j] = F.add[z[i + j]][F.mul[x][y]]
            return z

        def deg(a):
            return max([i for i, x in enumerate(a) if x], default=-1)

        def mmul(A, B):
            R = [[[0] for _ in range(4)] for _ in range(4)]
            for i, j, k in product(range(4), repeat=3):
                R[i][j] = padd(R[i][j], pmul(A[i][k], B[k][j]))
            return R
        for _ in range(25):
            j = rng.randint(2, 6)
            while True:
                ys = [rng.choice(sub) for _ in range(j)]
                if all(ys[i] != ys[i - 1] for i in range(j)):
                    break
                if q == 2 and j % 2:
                    j += 1
            W = [[[int(a == b)] for b in range(4)] for a in range(4)]
            for y in ys:
                c = rng.randint(1, F.q - 1)
                N = ((y, 1), (F.neg[F.mul[y][y]], F.neg[y]))
                C = ((0, c), (bar[c], 0))
                W = mmul(W, [[[int(a == b), F.mul[N[a // 2][b // 2]][C[a % 2][b % 2]]]
                              for b in range(4)] for a in range(4)])
            tr = [0]
            e2 = [0]
            for a in range(4):
                tr = padd(tr, W[a][a])
                for b in range(a):
                    e2 = padd(e2, pmul(W[a][a], W[b][b]))
                    e2 = padd(e2, [F.neg[x] for x in pmul(W[a][b], W[b][a])])
            # symplectic: W^T Om W = Om, Om = J x K
            Om = [[[0]] * 4 for _ in range(4)]
            Om[0][3] = Om[1][2] = [1]
            Om[2][1] = Om[3][0] = [F.neg[1]]
            T = mmul(mmul([list(r) for r in zip(*W)], Om), W)
            ok &= all(deg(padd(T[a][b], [F.neg[Om[a][b][0]]])) < 0
                      for a in range(4) for b in range(4))
            ok &= deg(tr) <= j and deg(e2) == 2 * j
    check(ok, "75 random words: W symplectic, trace of degree <= j, e2 of degree 2j")


def check_planted(save):
    print("-- planted errors")
    G = Group('E', 4, 3)
    check(cycle(System(G, G.component()).graph(1), 4) is not None,
          "planted: the graph for n=3 (r too small) used for n=4, C_8 found")
    check(through_one(Group('Q', 3, 4, r=1), 4) is not None,
          "planted: same for degrees q and q^2, C_8 found")
    check(through_one(Group('K', 4, 6, extra=2), 6) is not None,
          "planted: central subgroup with u_2, 2 = n/3, C_12 found")
    G = Group('K', 4, 7)
    g = Around(G)

    class Two(dict):
        def __missing__(self, v):
            if v[0] == 'p':
                out = [l + (c,) for l in g[v] for c in (0, 1)]
            else:
                out = g[v[:3]]
            self[v] = out
            return out
    check(cycle(Two(), 7, [('p', G.canon(G.one))]) is not None,
          "planted: two copies of the lines for n=7 in Theorem 1, C_14 found")
    col, k = save
    col = [row[:] for row in col]
    N, c = len(col), col[0][N2 := len(col) // 2]
    found = False
    for v in range(N2, N):                       # recolour one pair
        old = col[0][v]
        if old == c:
            continue
        col[0][v] = col[v][0] = c
        if bad_class_one(col, c, 3):
            found = True
            break
        col[0][v] = col[v][0] = old
    check(found and bad_class(col, k, 3) == c, "planted: one pair recoloured, C_6 found")
    col[3][5] = None
    check(bad_class(col, k, 3) is not None, "planted: one pair without colour, found")


def bad_class_one(col, c, half):
    adj = [[v for v, x in enumerate(row) if x == c and v != u]
           for u, row in enumerate(col)]
    return cycle(adj, half)


class Packing:
    """coordinates and labels of Section 6 (kind E or K, H = 1 mod t^2)"""

    def __init__(self, kind, q, n):
        G = self.G = Group(kind, q, n)
        F = self.F = G.F
        r, m = G.r, G.m
        self.q, self.delta = q, D_of(n) if kind == 'E' else d_of(n)
        elems = set()
        for co in product(range(q), repeat=3 * r):      # the whole group
            a = [1] + list(co[:r])
            b = [0] + list(co[r:2 * r])
            c = [0] + list(co[2 * r:])
            bc = [0] * m
            for i in range(m):
                for j in range(m - i):
                    bc[i + j] = F.add[bc[i + j]][F.mul[b[i]][c[j]]]
            num = bc[:]
            num[0] = F.add[num[0]][1]
            d = []
            for i in range(m):                          # d = (1+bc)/a
                v = num[i]
                for j in range(1, i + 1):
                    v = F.add[v][F.neg[F.mul[a[j]][d[i - j]]]]
                d.append(v)
            elems.add(G.canon(tuple(a + b + c + d)))
        self.elems = sorted(elems)
        self.T = [g for g in self.elems if self.c12(g) == 0]
        fib, fibT = {}, {}
        for g in self.elems:
            fib.setdefault((self.c12(g), self.c11(g), self.c21(g)), []).append(g)
        for g in self.T:
            fibT.setdefault((F.neg[self.c11(g)], self.c21(g)), []).append(g)
        self.fib, self.fibT = fib, fibT
        self.rest = len(fib[0, 0, 0])

    def c11(self, g):
        return g[1]

    def c12(self, g):
        return g[self.G.m + 1]

    def c21(self, g):
        return g[2 * self.G.m + 1]

    def p(self, x):
        return self.fib[x[0], x[1], x[2]][x[3]]

    def gam(self, z):
        return self.fibT[z[1], z[2]][z[3]]

    def line(self, y, g):
        """the element of T on the line g U_y"""
        u = self.G.U[y][self.F.neg[self.c12(g)]]
        return self.G.canon(self.G.mul(g, u))

    def times(self, g, h):
        return self.G.canon(self.G.mul(g, h))

    def block(self, I):
        return [(x1, x2, x3, j) for x1 in range(self.q) for x2 in range(self.q)
                for x3 in I for j in range(self.rest)]


def check_packing():
    print("-- Theorem 3, labels and placements")
    for kind, q, n, s, w in (('E', 3, 4, 3, 3), ('E', 3, 3, 2, 3), ('K', 4, 4, 1, 2)):
        P = Packing(kind, q, n)
        F = P.F
        check(len(P.elems) == q ** P.delta and len(P.T) == q ** (P.delta - 1)
              and len(P.fib) == q ** 3, f"kind {kind}, n={n}, q={q}: {len(P.elems)} elements")
        # key: lambda_11 = x1 z1 - x2 - z2
        rng = random.Random(7)
        if kind == 'E':
            v = q // w
            I, shift = list(range(v)), [i * v for i in range(w)]
        else:
            I, shift = [0, 1], [0, 2]
        B = P.block(I)
        ok = True
        for _ in range(60):
            x, z = rng.choice(B), rng.choice(B)
            rep = P.line(z[0], P.p(x))
            lam = [t for t in P.T if P.times(t, rep) == P.gam(z)]
            key = F.add[F.mul[x[0]][z[0]]][F.neg[F.add[x[1]][z[1]]]]
            ok &= len(lam) == 1 and P.c11(lam[0]) == key
        check(ok, "    label unique, its key is x1 z1 - x2 - z2 (60 random pairs)")
        omega = rng.randrange(q)
        pts, lines = [], {}
        for c in shift:
            th = rng.choice([t for t in P.T if P.c21(t) == c])
            pts += [P.times(th, P.p(x)) for x in B]
        N = len(pts)
        nl = 0
        for c in shift:
            for _ in range(s):
                th = rng.choice([t for t in P.T if P.c21(t) == F.add[c][omega]])
                for z in B:
                    lines.setdefault((z[0], P.times(th, P.gam(z))), []).append(N + nl)
                    nl += 1
        check(len(set(pts)) == N and max(map(len, lines.values())) <= s,
              "    points injective, a line has at most s preimages")
        adj = [[] for _ in range(N + nl)]
        for i, g in enumerate(pts):
            for y in range(q):
                for l in lines.get((y, P.line(y, g)), ()):
                    adj[i].append(l)
                    adj[l].append(i)
        check(cycle(adj, n) is None,
              f"    placement with {N}+{nl} vertices, {sum(map(len, adj))//2} edges: no C_{2*n}")

    # one complete small case: n=3, q=3, w=1, three blocks of 27 points
    P = Packing('E', 3, 3)
    F, T, q = P.F, P.T, 3
    B = P.block(range(3))
    invT = {t: next(u for u in T if P.times(t, u) == P.G.one) for t in T}
    lab = {}
    for i, x in enumerate(B):
        for j, z in enumerate(B):
            lab[i, j] = P.times(P.gam(z), invT[P.line(z[0], P.p(x))])
    placements = []
    for a in range(3):
        for omega in range(3):
            ch = [[t for t in T if P.c21(t) == (0 if b == a else omega)] for b in range(3)]
            for th in product(*ch):
                placements.append((a, {b: P.times(invT[th[b]], th[a])
                                       for b in range(3) if b != a}))
    cnt, two = {}, {}
    for a, E in placements:
        for b, l in E.items():
            cnt[a, b, l] = cnt.get((a, b, l), 0) + 1
            for b2, l2 in E.items():
                if b2 != b:
                    key = (a, b, l, b2, P.c11(l2))
                    two[key] = two.get(key, 0) + 1
    T0 = q ** 2
    check(len(cnt) == 6 * 9 and set(cnt.values()) == {T0} and set(two.values()) == {T0 // q},
          f"n=3, q=3, {len(placements)} placements: all degrees {T0}, second condition {T0//q}")
    rng = random.Random(3)
    coin = {(a, b, A): rng.choice((a, b)) for a in range(3) for b in range(a) for A in range(3)}

    def good(a, E):
        return [b for b, l in E.items() if coin[max(a, b), min(a, b), P.c11(l)] == a]
    colour = {}
    used = []
    pool = sorted(placements, key=lambda z: -len(good(*z)))
    for a, E in pool:                     # greedy cover; labels against a coin are ignored
        new = [b for b in good(a, E) if (min(a, b), max(a, b), E[b]) not in colour]
        if new:
            for b in new:
                colour[min(a, b), max(a, b), E[b]] = len(used)
            used.append((a, E))
    col = [[None] * 81 for _ in range(81)]
    inner, c0 = trivial(28)
    for a in range(3):
        for i in range(27):
            col[27 * a + i][27 * a:27 * a + 27] = inner[i][:27]
    for a in range(3):
        for b in range(a):
            for i, x in enumerate(B):
                for j, z in enumerate(B):
                    A = (x[0] * z[0] - x[1] - z[1]) % 3
                    l = lab[i, j] if coin[a, b, A] == a else lab[j, i]
                    c = c0 + colour[b, a, l]
                    col[27 * a + i][27 * b + j] = col[27 * b + j][27 * a + i] = c
    check(len(colour) == 27 and bad_class(col, c0 + len(used), 3) is None,
          f"    K_81 in {c0}+{len(used)} colours by coins and labels, no C_6")


def check_constants():
    print("-- constants")
    # Theorem 1: g/B^(d/(d-1)) >= c  iff  g^(d-1) >= c^(d-1) B^d
    def least(d, c):
        A = Fraction(2 ** d - 1, 2 ** (d - 1) - 1)
        good = True
        for g, B in ((1, 1 + A), (2, 3 + A), (2 ** d - 2, 2 ** (d - 1) * A)):
            good &= g ** (d - 1) >= c ** (d - 1) * B ** d
        return good
    ds = sorted({d_of(n) for n in range(3, 90)})
    check(all(least(d, Fraction(16, 100)) for d in ds), "0.16 in Theorem 1 for 3 <= n < 90")
    check(all(least(d, Fraction(28, 100)) for d in ds if d >= 8) and d_of(6) == 8
          and not least(5, Fraction(28, 100)), "0.28 in Theorem 1 for 6 <= n < 90")
    ok = all(3 * (d_of(n) - 1) <= 4 * n - 3 and 2 * (e_of(n) - 2) <= 5 * n - 6
             and e_of(n) >= 6 and D_of(n) == (3 * (n - 1) + 1) // 2 for n in range(3, 500))
    check(ok, "d-1 <= (4n-3)/3, e-2 <= (5n-6)/2, e >= 6, D = ceil(3(n-1)/2) for n < 500")
    # real recursion of Theorem 1 and 2 for many k: R_k > N
    bad1 = bad2 = 0
    for n in range(3, 13):
        d, e = d_of(n), e_of(n)
        top = 1
        while 2 * top <= n - 1:
            top *= 2
        for i in range(400):
            k = int(1.13 ** i) + 1
            best = 1
            q = 1
            while (2 ** d - 1) * (q ** (d - 1) - 1) <= k * (2 ** (d - 1) - 1):
                Q = q ** (d - 1)
                c0 = (2 ** d - 1) * (Q - 1) // (2 ** (d - 1) - 1)
                g = (k - c0) // Q + 1
                g = g if g < 2 else g - g % 2
                best = max(best, g * q ** d)
                q *= 2
            bad1 += best < 0.16 * k ** (1 + 1 / (d - 1)) * (1 - 1e-9)
            bound = k * min(k ** (4 / (5 * n - 6)), n * k ** (2 / (5 * n - 6))) / 44
            best = 1
            q = 1
            while 17 * q ** (e - 2) <= 4 * k:
                M = q ** (e - 2)
                g = 1
                while 4 * (2 * g) * M + 13 * M <= 4 * k:
                    g *= 2
                best = max(best, g * min(q, top) * q ** (e - 1))
                q *= 2
            bad2 += best < bound * (1 - 1e-9)
    check(bad1 == 0 and bad2 == 0, "both bounds against the recursions, n <= 12, 400 values of k")
    # Theorem 3: n^(D-1) (2(n-1)/n^2)^D >= c^(D-1)
    for n, c in ((4, Fraction(11738, 10000)), (6, Fraction(13879, 10000))):
        D = D_of(n)
        check(n ** (D - 1) * Fraction(2 * (n - 1), n * n) ** D >= c ** (D - 1),
              f"C_{2*n}: constant {float(c)}, power {D}/{D-1}")
    for n, c1, c2 in ((7, Fraction(9057, 10000), Fraction(4510, 10000)),
                      (8, Fraction(9258, 10000), Fraction(4624, 10000))):
        d = d_of(n)
        ok = 2 * c1 ** (d - 1) <= 1 and \
            (1 - Fraction(1, 2 ** d)) ** (d - 1) >= c2 ** (d - 1) * 2 ** d
        check(ok, f"C_{2*n}: constants {float(c1)} and {float(c2)}, power {d}/{d-1}")
    ok = True
    for num in range(1, 200):
        a = Fraction(num, 100)
        t1, t2 = 3 / (4 * a), min(4 / (5 * a), 1 + 2 / (5 * a))
        before = max(Fraction(1, 2) + 1 / (2 * a), 2 / (3 * a), 1)
        now = max(t1, t2, before)
        if a <= Fraction(7, 20):
            want = t1
        elif a <= Fraction(2, 5):
            want = 1 + 2 / (5 * a)
        elif a <= Fraction(3, 5):
            want = 4 / (5 * a)
        else:
            want = before
        ok &= now == want and (now > before) == (a < Fraction(3, 5))
    check(ok, "table of exponents, alpha = 0.01 ... 1.99")


def main():
    check_K()
    check_E()
    save = check_Q()
    check_words()
    check_planted(save)
    check_packing()
    check_constants()
    print("ALL CHECKS PASSED" if not FAIL else f"{len(FAIL)} CHECKS FAILED")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
