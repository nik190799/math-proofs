"""Upper bounds for the cost of one colour (note.md, Sections 5 to 7).

Integers only.  Probabilities are stored as integers on the scale S = 10^9 and every
rounding goes in the direction that keeps the result an upper bound.  K is the list size.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import comb

import numpy as np

S = 10 ** 9        # scale of probabilities
NT = 32            # positions t = i/NT are used, 0 <= i <= NT


class Refused(Exception):
    """raised when a check fails"""


def need(cond, *what):
    if not cond:
        raise Refused(*what)


def up(x):
    return -((-x.numerator * S) // x.denominator)


def dn(x):
    return (x.numerator * S) // x.denominator


def cdiv(a, b):
    return -((-a) // b)


def mulup(a, b):
    """a*b/S rounded up; a and b are at most 4*10^9 in absolute value"""
    return -((-(a * b)) // S)


def slice_prob(n, u, s):
    """probability that a fixed u-set lies in a uniform s-subset of n points"""
    return F(comb(n - u, s - u), comb(n, s)) if u <= s <= n else F(0)


def least_overlap(n, places):
    """least sum over n points of C(mult, 2) when the multiplicities add up to places"""
    a, b = divmod(places, n)
    return (n - b) * a * (a - 1) // 2 + b * a * (a + 1) // 2


class Family:
    """bounds for tails of size m = K-1"""

    def __init__(self, m):
        self.m = m
        types = set()                       # three different m-sets: union size, pair overlaps
        for a, x, y, z in product(range(m + 1), repeat=4):
            if max(a + x + y, a + x + z, a + y + z) <= m and max(a + x, a + y, a + z) < m:
                q = (a + x, a + y, a + z)
                types.add((3 * m - sum(q) + a, q))
        self.triples = sorted(types)

    # ---- numbers b, c with  1 <= j - b C(j,2) + c C(j,3)  for j = 1..k
    @staticmethod
    @lru_cache(None)
    def coef(k, b60):
        """least c on the scale 1/1000 for b = b60/60"""
        need(0 <= b60 <= 60, "b")
        c = F(0)
        for j in range(3, k + 1):
            c = max(c, (1 - j + F(b60, 60) * comb(j, 2)) / comb(j, 3))
        return -((-c.numerator * 1000) // c.denominator)

    def excess(self, P, n, k):
        """least sum over the pairs of (P[union] - P[2m]) for k tails on n points"""
        m, T, pairs, X = self.m, least_overlap(n, self.m * k), comb(k, 2), 0
        for q in range(1, m):
            x = min(T, pairs)
            X = X + x * (P[2 * m - q] - P[2 * m - q + 1])
            T -= x
        return X

    @lru_cache(None)
    def union(self, n, kmax):
        """[k, s]: bound for P(a uniform s-subset of n points contains one of k tails)"""
        m = self.m
        out = np.zeros((kmax + 1, n + 1), dtype=np.int64)
        U = range(3 * m + 1)
        fr = [[slice_prob(n, u, s) for s in range(n + 1)] for u in U]
        hi = np.array([[up(x) for x in row] for row in fr], dtype=np.int64)
        lo = np.array([[dn(x) for x in row] for row in fr], dtype=np.int64)
        # increments P[u-1]-P[u] must grow as u falls (used by excess)
        for s in range(n + 1 if n >= 2 * m else 0):
            inc = [fr[u - 1][s] - fr[u][s] for u in range(m + 2, 2 * m + 1)]
            need(all(x >= y for x, y in zip(inc, inc[1:])), "convexity", n, s)
        step = np.array([[dn(fr[u - 1][s] - fr[u][s]) if u else 0 for s in range(n + 1)] for u in U], dtype=np.int64)
        low = lo.copy()
        for u in range(2 * m - 1, m, -1):       # lower values of P[u] built from the steps
            low[u] = low[u + 1] + step[u + 1]
        for k in range(1, kmax + 1):
            best = k * hi[m]
            if k > 1 and n >= 2 * m:
                X = self.excess(low, n, k)
                opts = [(F(2, k), 0, 1)]
                if k > 2:
                    opts += [(F(b, 60), self.coef(k, b), th) for b in range(15, 61, 3) for th in (0, F(1, 2), 1)]
                for b, c, th in opts:
                    th = F(th)
                    A = np.zeros(n + 1, dtype=np.int64)
                    if c:
                        g = b * (1 - th) / (k - 2)
                        for u, q in self.triples:
                            if q != tuple(sorted(q)):
                                continue
                            pay = sum(low[2 * m - z] - low[2 * m] for z in q)
                            A = np.maximum(A, cdiv(c * hi[u], 1000) - (g.numerator * pay) // g.denominator)
                    bt = b * th
                    val = (k * hi[m] - (b.numerator * comb(k, 2) * low[2 * m]) // b.denominator
                           - (bt.numerator * X) // bt.denominator + comb(k, 3) * A)
                    best = np.minimum(best, val)
            out[k] = np.minimum(S, best)
        return np.maximum.accumulate(out, 0)

    def least_matching(self, n, k):
        if k < 2:
            return 0
        return cdiv(least_overlap(n, self.m * k), k - 1 if k % 2 == 0 else k)

    @lru_cache(None)
    def hit(self, n, kmax):
        """[k, i]: bound for P(E contains one of k tails), points in E independently with probability i/NT"""
        m, cap = self.m, 400
        out = np.zeros((kmax + 1, NT + 1), dtype=np.int64)
        for i in range(1, NT):
            t = F(i, NT)
            gain = [(1 - 2 * t ** m + t ** (2 * m - q)) / (1 - t ** m) ** 2 for q in range(1, m)]
            need(all(g >= 1 for g in gain), "gain")
            g = [dn(x) for x in gain]
            r = [S]
            for k in range(1, cap):
                r.append(min(r[max(k - q, 0)] * g[q - 1] // S for q in range(1, m)) if r[-1] < 50 * S else r[-1])
            for k in range(1, kmax + 1):
                p = dn((1 - t ** m) ** k)
                out[k, i] = S - min(S, p * r[min(self.least_matching(n, k), cap - 1)] // S)
        out[1:, NT] = S
        return np.maximum.accumulate(out, 0)


def envelope(u):
    """integer values (upwards) at 0..K of a concave function above u, as (value, slope) data"""
    K = len(u) - 1
    h = [0]
    for i in range(1, K + 1):
        while len(h) > 1 and (u[h[-1]] - u[h[-2]]) * (i - h[-1]) <= (u[i] - u[h[-1]]) * (h[-1] - h[-2]):
            h.pop()
        h.append(i)
    return h


class Colour:
    """bounds for a colour with l left and r right lists; n = number of the other colours"""

    def __init__(self, k, n, kmax):
        self.fam = Family(k - 1)
        self.k, self.n, self.kmax = k, n, kmax
        m = self.m = k - 1
        fr = [[slice_prob(n, u, j) for j in range(n + 1)] for u in range(3 * m + 1)]
        self.ws = (np.array([[up(x) for x in r] for r in fr], dtype=np.int64), np.array([[dn(x) for x in r] for r in fr], dtype=np.int64))
        ft = [[F(i, NT) ** u for i in range(NT + 1)] for u in range(3 * m + 1)]
        self.wt = (np.array([[up(x) for x in r] for r in ft], dtype=np.int64), np.array([[dn(x) for x in r] for r in ft], dtype=np.int64))
        self.full = self.fam.union(n, kmax)
        self.hit = self.fam.hit(n, kmax)
        self.hit_in = self.fam.hit(n - m, kmax)[:, ::-1]
        self.pair = np.array([up(F(comb(n - 2 * m, j - m), comb(n, j))) if m <= j <= n - m else 0 for j in range(n + 1)], dtype=np.int64)
        self.bin = np.array([[dn(comb(n, j) * F(i, NT) ** j * (1 - F(i, NT)) ** (n - j)) for i in range(NT + 1)] for j in range(n + 1)], dtype=np.int64)
        self.unit = cdiv(S, n + 1)

    @lru_cache(None)
    def clear(self, u):
        """[k, j]: bound for P(one of k tails misses E | a fixed u-set lies in E), |E| = j"""
        n, out = self.n, np.zeros((self.kmax + 1, self.n + 1), dtype=np.int64)
        if u < n:
            tab = self.fam.union(n - u, self.kmax)
            for j in range(u, n + 1):
                out[:, j] = tab[:, n - j]
        return out

    def side(self, l, r, on_slices, bs):
        """[s, point]: bound for P(B_c) summed over the l lists, s disjoint pairs; bs: values 60 b"""
        m = self.m
        hi, lo = self.ws if on_slices else self.wt
        U = (self.clear(m) if on_slices else self.hit_in)[:r + 1]
        J = U.shape[1]
        D = U - U[::-1]                                    # index s_e ; r - s_e = number of lost lists
        s = np.arange(l * r + 1)
        z = l * r - s
        best = np.minimum(S, l * mulup(hi[m], U[r]))[None, :].repeat(len(s), 0)
        for b in [None] + list(bs):
            bb = F(2, l) if b is None else F(b, 60)
            c = 0 if b is None else self.fam.coef(l, b)
            if l == 1:
                bb = F(0)
            g = bb * (l - 1) / 2
            corr = np.where(D >= 0, (lo[2 * m] * np.maximum(D, 0)) // S, -mulup(hi[2 * m], np.maximum(-D, 0)))
            phi = mulup(hi[m], U) - (g.numerator * corr) // g.denominator
            val = np.empty_like(best)
            for j in range(J):
                h = envelope(phi[:, j].tolist())
                f = phi[:, j].tolist()
                pos = np.searchsorted(np.array(h) * l, s, side='right') - 1
                pos = np.minimum(pos, len(h) - 2)
                a = np.array(h)[pos]
                e = np.array(h)[pos + 1]
                fa, fe = phi[a, j], phi[e, j]
                val[:, j] = l * fa + cdiv((s - l * a) * (fe - fa), e - a)
            # replacing the conditional probabilities by U needs  P[m] >= (b/2)(l-1) P[m+1]
            top = m + 1 if c else 2 * m
            ok = g.numerator * hi[top] <= g.denominator * lo[m]
            if c:
                add, valid = self.triple_term(l, r, on_slices, U, D, hi, lo, bb, c, z)
                val = val + add
                ok = ok[None, :] & valid[:, None]
            best = np.where(ok & (val < best), val, best)
        return best

    def triple_term(self, l, r, on_slices, U, D, hi, lo, b, c, z, zcap=12):
        m = self.m
        Z = sorted(((x, y, w) for x in range(r + 1) for y in range(x, r + 1) for w in range(y, r + 1) if x + y + w <= zcap), key=sum)
        tot = np.array([sum(q) for q in Z])
        ZZ = np.array(Z)
        d = [D[r - ZZ[:, i]] for i in range(3)]
        Q = [np.maximum(0, d[i] + d[(i + 1) % 3]) // 2 for i in range(3)]      # lower bounds for pairs
        g = b / (l - 2)
        inc = [np.maximum(0, lo[2 * m - q] - hi[2 * m]) for q in range(m)]
        PQ = [[(inc[q] * Q[i]) // S for q in range(m)] for i in range(3)]
        FF = np.zeros_like(Q[0])
        for u, q in self.fam.triples:
            Y = (self.clear(u) if on_slices else U)[r - ZZ[:, 2]]
            pay = PQ[0][q[0]] + PQ[1][q[1]] + PQ[2][q[2]]
            FF = np.maximum(FF, cdiv(c * mulup(hi[u], Y), 1000) - (g.numerator * pay) // g.denominator)
        last = np.searchsorted(tot, np.minimum(z, zcap), side='right') - 1
        best = None
        for q in (0, 2, 4, 8, zcap):
            B = np.zeros_like(FF[0]) if q == 0 else np.max(cdiv(FF[1:], tot[1:, None]) * (tot[1:, None] <= q), 0)
            A = np.maximum.accumulate(np.maximum(0, FF - B * tot[:, None]), 0)[last]
            v = comb(l, 3) * A + comb(l - 1, 2) * B * z[:, None]
            best = v if best is None else np.minimum(best, v)
        return best, z <= zcap

    @lru_cache(None)
    def tables(self, l, r, bs):
        """(slices, positions): [s, j] bounds for h_j and [s, i] bounds for P(B_c | t = i/NT)"""
        n = self.n
        s = np.arange(l * r + 1)[:, None]
        one = np.minimum(self.full[l], self.full[r][::-1])[None, :]
        A = np.minimum(np.minimum(one, s * self.pair), np.minimum(self.side(l, r, True, bs), self.side(r, l, True, bs)[:, ::-1]))
        har = mulup(self.hit[l], self.hit[r][::-1])[None, :]
        H = np.minimum(har, np.minimum(self.side(l, r, False, bs), self.side(r, l, False, bs)[:, ::-1]))
        return np.maximum(A, 0), np.maximum(H, 0)

    def rest(self, y):
        y = np.asarray(y, dtype=np.int64)
        need(len(y) == NT + 1 and (y >= 0).all() and (y <= 10 ** 6).all(), "weights")
        return y, np.maximum(0, self.unit - (self.bin @ y) // 10 ** 6)

    def cost(self, l, r, bs, y):
        """[s]: bound for P(B_c), from weights y (scale 10^-6)"""
        A, H = self.tables(l, r, bs)
        y, q = self.rest(y)
        return cdiv(H @ y, 10 ** 6) + cdiv(A @ q, S) + 1

    def coarse(self, windows):
        """[l, r]: bound that does not use s"""
        A = np.minimum(self.full[:, None, :], self.full[None, :, ::-1])
        # sum over the lists on one side, no correction
        inner = self.clear(self.m)
        c1 = np.arange(self.kmax + 1)[:, None, None] * mulup(self.ws[0][self.m], inner)[None, :, :]
        A = np.minimum(A, np.minimum(c1, c1.transpose(1, 0, 2)[:, :, ::-1]))
        H = mulup(self.hit[:, None, :], self.hit[None, :, ::-1])
        g = None
        for y in windows:
            y, q = self.rest(y)
            v = cdiv(H @ y, 10 ** 6) + cdiv(A @ q, S) + 1
            g = v if g is None else np.minimum(g, v)
        return g
