#!/usr/bin/env python3
"""Exact check of the certificate cert_k6.json (proof: ../note.md).

    python3 check.py cert_k6.json [processes]       last line: PROVED: n(6) >= ...

Integers only; needs numpy, gcc, and onerec.c and ovrec.c next to it.  A file for (k, N) shows that no jam of k-lists has at most N lists.
From the file come only: nodes and weights in t, the times and sizes of the tables for the recursion, the numbers of colours for which
Lemma 12 is used, the block sizes, the prices p, mu, and a hint rho (used to skip hopeless columns; the result is never less than it).
"""
import json, os, subprocess, sys, tempfile, time
from itertools import product
from math import comb, factorial
import multiprocessing

import numpy as np

Pool = multiprocessing.get_context('fork').Pool

T = 10 ** 12          # scale of the nodes t and of the tables
Y = 10 ** 9           # scale of the weights and of the costs per node
Z = 10 ** 12          # scale of cost, p, mu, rho
X = 10 ** 15          # scale of the lines of Lemma 8
J = 8                 # number of steps in Lemma 8
BIG = 1 << 220        # scale used while the tables are built


class Refused(Exception):
    pass


def need(c, *what):
    if not c:
        raise Refused(*what)


def cdiv(a, b):
    return -((-a) // b)


def first_moment(k, N, v):
    """closed by a uniform s-subset?  (fact (c) of the note; |L| <= |R|)"""
    for s in range(v + 1):
        a, b, c = comb(v - k, s), comb(v - k, s - k) if s >= k else 0, comb(v, s)
        if N * b < c and N * (a + b) < 2 * c:
            return True
    return False


def open_palettes(k, N):
    out, v = [], 2 * k - 1
    while v * (v - 1) <= k * (k - 1) * N:
        if v * cdiv(v - 1, k - 1) <= k * N and not first_moment(k, N, v):
            out.append(v)
        v += 1
    return out


def defect(n, t, y):
    """sum over j of max(0, 1/(n+1) - sum_i y_i b_j(t_i)), on the scale Z, rounded up"""
    tot, den = 0, Y * T ** n
    rows = [[1] for _ in t], [[1] for _ in t]
    for i, x in enumerate(t):
        for _ in range(n):
            rows[0][i].append(rows[0][i][-1] * x)
            rows[1][i].append(rows[1][i][-1] * (T - x))
    for j in range(n + 1):
        have = comb(n, j) * sum(w * rows[0][i][j] * rows[1][i][n - j] for i, w in enumerate(y))
        tot += max(0, den - (n + 1) * have)
    return cdiv(tot * Z, (n + 1) * den)


def triple_types(m):
    """three different m-sets, not pairwise disjoint: (size of the union, sizes of the pairwise intersections)"""
    out = set()
    for a, x, y, z in product(range(m + 1), repeat=4):
        if max(a + x + y, a + x + z, a + y + z) <= m and max(a + x, a + y, a + z) < m and a + x + y + z:
            q = tuple(sorted((a + x, a + y, a + z)))
            out.add((3 * m - sum(q) + a, q))
    return sorted(out)


def least_overlap(n, places):
    a, b = divmod(places, n)
    return (n - b) * comb(a, 2) + b * comb(a + 1, 2)


REC = {}               # REC[n][x][q] / 2^30: upper bound for the probability that one of q tails among n colours lies in E, q <= QR
QR, GR, KM = 24, 6, 24 # the recursion is run for at most QR tails, with cap GR and KM times at once
ZR = 14                # largest number of pairs of tails that meet for which Lemmas 9 and 10 are used
HERE = os.path.dirname(os.path.abspath(__file__))


def compile_rec(m, name='onerec'):
    exe = tempfile.mkdtemp() + '/' + name
    subprocess.run(['gcc', '-O3', '-march=native', f'-DM={m}', f'-DKM={KM}', '-o', exe, HERE + '/' + name + '.c'], check=True)
    return exe


def recursion(a):
    """run onerec.c for one n"""
    exe, n, xs = a
    need(0 < len(xs) <= KM, "times")
    z = subprocess.run([exe, str(n), str(GR), str(QR)] + [str(x) for x in xs], check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout
    return n, parse(z, xs)


QO, EO, STEP, GO = range(8, 19), 24, 3, 5       # Lemma 12 is used for these q and for excess e < EO; ovrec.c is run with cap GO
FINE = 1 << 60         # scale of the gains in Lemma 12


def worst_product(P, m, rows, L, cap):
    """[x], x = 0..L: least product over the rows of 1 - P[m - i_g], 0 <= i_g <= cap, sum of the i_g <= x; scale FINE, down"""
    a = [FINE] * (L + 1)
    for _ in range(rows):
        a = [min(a[x - i] * (FINE - P[m - i][1]) // FINE for i in range(min(cap, x) + 1)) for x in range(L + 1)]
    return a


def edge_load(m, k):
    """a simple graph with k edges and degrees <= m has an edge whose two degrees add up to at most this + 2"""
    return max(s for s in range(2, 2 * m + 1) if min(cdiv(a + a * (s - a), 2) for a in range(cdiv(s, 2), m + 1) if s - a >= 1) <= k) - 2


def gains(m, q, x, kmax):
    """Lemma 12: G[k][e], scale FINE, down, for time x/T"""
    P = [(x ** i * FINE // T ** i, cdiv(x ** i * FINE, T ** i)) for i in range(2 * m + 1)]
    c, top = x * (T - x) * FINE // T ** 2, 2 * m + EO
    W = {i: worst_product(P, m, q - 2, top, min(2 * i, m - 1)) for i in range(1, m)}
    val = lambda i, h, L: c * P[2 * m - 1 - h][0] // FINE * W[i][L] // FINE
    G = [[0] * (EO + 1)]
    for k in range(1, kmax + 1):
        row = []
        for e in range(EO + 1):
            stay, low = G[k - 1][e], G[k - 1][max(e - 1, 0)]
            r = []
            for i in range(1, m):
                L = edge_load(m, k) if i == 1 and e == 0 else 2 * m - 2 * i + e
                y = 0 if 2 * i >= m and L >= 2 * m else val(i, i, L)
                v = y + min(stay, low)
                if e:
                    v = max(v, low + (y if i == 1 else min(val(2, h, 2 * m - 2 * h + e) for h in (1, 2)) if i == 2 else 0))
                r.append(v)
            row.append(min(r))
        G.append(row)
    return G


def improve(a):
    """Lemma 12 for all tables with n colours; returns the new REC[n]"""
    exe, m, n, tab = a
    need(m >= 5 and comb(n, m) >= QR, "Lemma 12")                                       # so that a tail can always be added
    xs = sorted(tab)
    want = [(q, m * q - n + e) for q in QO if m * q > n for e in range(0, EO + 1, STEP)]
    if not want:
        return n, tab
    z = subprocess.run([exe, str(n), str(GO)] + [str(x) for x in xs], input=''.join(f'{q} {t}\n' for q, t in want), check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout
    rows = [[int(a) for a in r.split()] for r in z.split('\n') if r]
    need([(r[0], r[1]) for r in rows] == want and all(len(r) == len(xs) + 2 and 0 <= min(r) for r in rows), "recursion")
    ov = {(r[0], r[1], x): r[j + 2] for r in rows for j, x in enumerate(xs)}
    new = {x: list(tab[x]) for x in xs}
    for x in xs:
        for q in QO:
            K = m * q - n
            if K <= 0:
                continue
            G = gains(m, q, x, m * q)
            none = ((T ** m - x ** m) * FINE // T ** m) ** q // FINE ** (q - 1)          # product, scale FINE, down
            u = [min(tab[x][q], ov[q, K + e // STEP * STEP, x]) for e in range(EO + 1)]
            b = [min(u[e], cdiv((FINE - none - min(G[k][e] for k in range(K, m * q + 1))) * 2 ** 30, FINE)) for e in range(EO)] + [u[EO]]
            new[x][q] = min(tab[x][q], max(b))
        for q in range(QR, 0, -1):                                                       # fewer tails: also bounded by more tails
            new[x][q - 1] = min(new[x][q - 1], new[x][q])
    return n, new


def parse(z, xs):
    rows = [[int(a) for a in r.split()] for r in z.split('\n') if r]
    need([r[0] for r in rows] == list(range(QR + 1)) and all(len(r) == len(xs) + 1 and 0 <= min(r) for r in rows), "recursion")
    return {x: [r[j + 1] for r in rows] for j, x in enumerate(xs)}


def none_table(m, n, x, Q, groups):
    """Lemmas 6 and 7: lower bounds (scale BIG) for the probability that none of q tails among n colours lies in E, q = 0..Q,
    where colours are in E independently with probability x/T; made nonincreasing and convex in q"""
    P = [(x ** u * BIG // T ** u, cdiv(x ** u * BIG, T ** u)) for u in range(3 * m + 1)]
    opts = {1: (BIG - P[m][1], BIG ** 2)}               # opts[g] = (base, lam/base): Pr[none of g tails] >= base + lam * overlap
    for g in groups:
        base = BIG - g * P[m][1] + comb(g, 2) * P[2 * m][0] - comb(g, 3) * P[3 * m][1]
        if g == 2:
            low = P[2 * m - 1][0] - P[2 * m][1] - BIG // 2 ** 180
            need(all(P[2 * m - i][0] - P[2 * m][1] >= i * low for i in range(1, m)), "convexity")
        else:
            low = min((sum(P[2 * m - i][0] - P[2 * m][1] for i in q if i) - (g - 2) * (P[u][1] - P[3 * m][0])) // sum(q)
                      for u, q in triple_types(m))
        if base > 0 and low >= 0:
            opts[g] = base, low * BIG // base
    star = [BIG]                                       # star[h]: none of h tails with a common colour
    for h in range(1, cdiv(m * Q, n) + 1):
        star.append(((T - x) * BIG + x * out_pow(BIG - P[m - 1][1], h)) // T)
    out, lines, rec = [BIG], [], REC.get(n, {}).get(x, [0])
    for q in range(1, Q + 1):
        best = out_pow(opts[1][0], q)
        row = [(best, 0)] * max([1] + groups)                        # row[g-1] = (c, d): Pr[none] >= c + d * (sum of all |a & b|)
        for g, (base, lam) in opts.items():
            e = q % g
            if 1 < g <= q and (e == 0 or e in opts):
                rest, la = opts[e] if e else (BIG, lam)
                K = cdiv(least_overlap(n, m * q) * (q // g * comb(g, 2) + comb(e, 2)), comb(q, 2))
                prod = out_pow(base, q // g) * rest // BIG
                best = max(best, prod * (BIG + min(lam, la) * K) // BIG)
                row[g - 1] = prod, prod * min(lam, la) * (q // g * comb(g, 2) + comb(e, 2)) // (BIG * comb(q, 2))
        for h in range(1, min(q, cdiv(m * q, n)) + 1):                                  # some colour lies in h of the tails
            best = max(best, star[h] * out[q - h] // BIG)
        if q < len(rec):
            best = max(best, BIG - (rec[q] * BIG >> 30))
        elif len(rec) > 1:                                                              # Harris for two groups of tails
            best = max(best, *(out[a] * out[q - a] // BIG for a in range(1, QR + 1)))
        out.append(min(out[-1], best))
        lines.append(row)
    raw = out[:]
    h = []                                             # lower convex hull
    for q in range(Q + 1):
        while len(h) > 1 and (out[h[-1]] - out[h[-2]]) * (q - h[-1]) >= (out[q] - out[h[-1]]) * (h[-1] - h[-2]):
            h.pop()
        h.append(q)
    for i, j in zip(h, h[1:]):
        for q in range(i + 1, j):
            out[q] = (out[i] * (j - q) + out[j] * (q - i)) // (j - i)
    return out, lines, raw


def out_pow(x, e):
    """x^e rounded down, scale BIG"""
    r = BIG
    for bit in bin(e)[2:]:
        r = r * r // BIG
        if bit == '1':
            r = r * x // BIG
    return r


def concave_steps(F, ax):
    """increments, rounded up and nonincreasing, of a concave function above F (axis ax: x = 0..q)"""
    F = np.moveaxis(F, ax, 0)
    H, q = F.copy(), len(F) - 1
    for i in range(q):
        for j in range(i + 2, q + 1):
            x = np.arange(i + 1, j).reshape((-1,) + (1,) * (F.ndim - 1))
            H[i + 1:j] = np.maximum(H[i + 1:j], cdiv(F[i] * (j - x) + F[j] * (x - i), j - i))
    d = np.maximum(0, np.diff(H, axis=0))
    return np.moveaxis(np.maximum.accumulate(d[::-1], 0)[::-1], 0, ax)


class Side:
    """tables for one side: tails lie in E with probability a = t^m, the opposite ones miss E with probability b"""

    def __init__(self, k, v, t, N, groups):
        m, n = k - 1, v - 1
        up = lambda x, s: np.array([cdiv(z * s, BIG) for z in x], dtype=np.int64)
        full = [none_table(m, n, T - x, N, groups) for x in t]                         # opposite tails among n colours
        out = list(zip(*[z[0] for z in full]))
        inner = [none_table(m, n - m, T - x, N, groups) for x in t]                    # among n - m colours
        inn = list(zip(*[z[0] for z in inner]))
        self.raw = np.array([up([BIG - z for z in r[:QR + 1]], Y) for r in [i[2] for i in inner]]).T        # [q <= QR, node], before the hull
        self.line = np.zeros((N + 1, len(t), max([1] + groups), 2), dtype=np.int64)     # [q, node, g]: (c, d), scale X, down
        for i, z in enumerate(full):
            for q in range(1, N + 1):
                for g, (c, d) in enumerate(z[1][q - 1]):
                    c, d = c * X // BIG, d * X // BIG
                    self.line[q, i, g] = c, d if c + d * (m - 1) * comb(q, 2) < 4 * X else 0       # no overflow in harris2
        self.hit = np.array([up([BIG - z for z in r], Y) for r in out])                # scale Y
        d = np.array([up([x - z for x, z in zip(p, q)], Y) for p, q in zip(inn, inn[1:])])            # increments of U, up, scale Y
        self.inc = np.maximum.accumulate(d[::-1], 0)[::-1]                             # made nonincreasing; inc[j-1] bounds U(j)-U(j-1)


class Rule:
    """one quadrature rule: Pr[B_c] <= sum_i y_i H(t_i) + defect"""

    def __init__(self, k, v, N, t, y, groups):
        need(type(t) is list and type(y) is list and 0 < len(t) == len(y) <= 200, "nodes")
        need(all(type(x) is int and 0 < x < T for x in t) and all(type(x) is int and 0 <= x <= Y for x in y), "nodes")
        need(sum(y) <= 2 * Y and k <= 8 and N <= 700, "sizes")
        need(groups in ([], [2, 3, 4]), "groups")                 # [] : plain Harris product, no Lemmas 6 and 7
        self.m, self.n = k - 1, v - 1
        self.y = np.array(y, dtype=np.int64)
        self.left, self.right = Side(k, v, t, N, groups), Side(k, v, [T - x for x in t], N, groups)
        self.defect = defect(v - 1, t, y)
        self.sep, self.wit, self.cuts, self.steps, self.near = {}, {}, {}, None, all(x in REC.get(n, {}) and T - x in REC[n] for n in range(self.m, self.n + 1) for x in t)
        if self.near:                                             # [colours, tails, node]: Pr[none hit], down, scale 2^30
            self.nl = np.array([[[2 ** 30 - min(2 ** 30, REC[max(n, self.m)][x][q]) for x in t] for q in range(QR + 1)] for n in range(self.n + 1)], dtype=np.int64)
            self.nr = np.array([[[2 ** 30 - min(2 ** 30, REC[max(n, self.m)][T - x][q]) for x in t] for q in range(QR + 1)] for n in range(self.n + 1)], dtype=np.int64)

    def separate(self, l, r):
        """[z, node], z = 0..ZR: Lemma 9, when at most z of the pairs of tails meet; scale Y"""
        if (l, r) not in self.sep:
            n, m, one = self.n, self.m, 2 ** 30
            f = lambda tab, q, e, w: one - (tab[w, q - e] * tab[n, e] >> 30)              # e tails among all colours, q - e among w
            w, out = np.arange(m, n - m + 1), []
            for z in range(ZR + 1):
                b = np.full(self.nl.shape[2], Y, dtype=np.int64)
                for e in range(max(0, z - r + 1), min(z, l - 1) + 1):
                    b = np.minimum(b, cdiv(cdiv(f(self.nl, l, e, w) * f(self.nr, r, z - e, n - w), one) * Y, one).max(0))
                out.append(b)
            self.sep[l, r] = np.array(out)
        return self.sep[l, r]

    def total(self, per_node):                     # entries <= Y, weights sum to <= 2Y: at most 2*10^18
        return cdiv(per_node @ self.y, Y * Y // Z) + self.defect

    def harris(self, l, r):
        """r may be an array"""
        return cdiv(self.right.hit[l] * self.left.hit[r], Y)

    def short(self, side, q):
        """increments for Lemma 3 made from at most q tails only (concavity is needed only there)"""
        if (side, q, 0) not in self.cuts:
            self.cuts[side, q, 0] = concave_steps((self.left if side else self.right).raw[:q + 1], 0)
        return self.cuts[side, q, 0]

    def nearly(self):
        """[side][marked e, colours w, x, node]: Lemma 10: x left (right) tails of which at most e are marked and the others lie on
        w colours, all outside one m-set: a tail is hit with probability at most this; scale Y, up"""
        if self.steps is None:
            n, m, one, res = self.n, self.m, 2 ** 30, []
            for tab, raw in ((self.nl, self.right.raw), (self.nr, self.left.raw)):
                F = np.zeros((ZR + 1, n + 1, QR + 1, tab.shape[2]), dtype=np.int64)
                w = np.minimum(np.arange(n + 1), n - m)
                for x in range(1, QR + 1):
                    for e in range(ZR + 1):
                        F[e, :, x] = F[e - 1, :, x] if e else 0
                        if e <= x:
                            F[e, :, x] = np.maximum(F[e, :, x], cdiv((one - (tab[w, x - e] * tab[n - m, e] >> 30)) * Y, one))
                res.append(np.minimum(F, raw))
            self.steps = res
        return self.steps

    def cut(self, side, q):
        """increments of a concave function on 0..q above nearly(): [marked e, colours w, x, node]"""
        if (side, q) not in self.cuts:
            self.cuts[side, q] = concave_steps(self.nearly()[side][:, :, :q + 1], 2)
        return self.cuts[side, q]

    def witness2(self, l, r, z, s):
        """[node]: Lemma 10, when at most z of the pairs of tails meet and s_c <= s; scale T"""
        if (l, r, z, s) not in self.wit:
            fl, fr = self.cut(0, l), self.cut(1, r)
            n, m = self.n, self.m
            g = np.union1d(l * np.arange(r + 1), r * np.arange(l + 1))
            g = np.append(g[g < s], s)
            w, best = np.arange(m, n - m + 1), np.full(fl.shape[3], 4 * T, dtype=np.int64)
            for e in range(max(0, z - r + 1), min(z, l - 1) + 1):
                p = cdiv(fl[e][w][:, g[:-1] // r] * fr[z - e][n - w][:, g[:-1] // l], Y * Y // T)       # [w, step, node]
                best = np.minimum(best, (p * np.diff(g)[None, :, None]).sum(1).max(0))
            self.wit[l, r, z, s] = best
        return self.wit[l, r, z, s]

    def harris2(self, l, r, s):
        """[s, node]: Harris' product when at least s of the pairs of tails are disjoint; Lemma 8; scale Y"""
        m, n = self.m, self.n
        out = np.repeat(self.harris(l, np.array([r])), len(s), 0)
        x0, y0 = least_overlap(n, m * l), least_overlap(n, m * r)
        S = least_overlap(n, m * (l + r)) - m * (l * r - s) - x0 - y0                  # to be shared by the two sides
        i = np.nonzero(S > 0)[0]
        if len(i):
            f = S[i][:, None] * np.arange(J + 1) // J
            a = np.minimum(x0 + f[:, :-1], (m - 1) * comb(l, 2))                       # the sums are at most this
            b = np.minimum(y0 + S[i][:, None] - f[:, 1:], (m - 1) * comb(r, 2))
            L, R = self.right.line[l], self.left.line[r]
            p = np.max([L[:, g, 0] + L[:, g, 1] * a[:, :, None] for g in range(L.shape[1])], 0)
            q = np.max([R[:, g, 0] + R[:, g, 1] * b[:, :, None] for g in range(L.shape[1])], 0)
            p, q = np.clip(Y - p // (X // Y), 0, self.right.hit[l]), np.clip(Y - q // (X // Y), 0, self.left.hit[r])
            out[i] = np.minimum(out[i], cdiv(p * q, Y).max(1))
        i = np.nonzero(l * r - s <= ZR)[0]
        if self.near and max(l, r) <= QR and len(i) and n >= 2 * m:
            out[i] = np.minimum(out[i], self.separate(l, r)[l * r - s[i]])
        return out

    def witness(self, l, r, s):
        """[s, node]: Lemma 3, the sum over i = 1..s of f(ceil(i/r)) g(ceil(i/l)), f, g the increments for left and right tails; scale T"""
        g = np.union1d(l * np.arange(r + 1), r * np.arange(l + 1))                     # both factors are constant on g[i] < x <= g[i+1]
        fl = self.right.inc if l > QR else self.short(0, l)
        fr = self.left.inc if r > QR else self.short(1, r)
        p = cdiv(fl[g[:-1] // r] * fr[g[:-1] // l], Y * Y // T)
        c = np.vstack([np.zeros((1, p.shape[1]), dtype=np.int64), np.cumsum(p * np.diff(g)[:, None], 0)])
        i = np.searchsorted(g, s, 'left')                                              # g[i-1] < s <= g[i]
        j = np.maximum(i - 1, 0)
        return c[j] + (s - g[j])[:, None] * p[j]

    def cost(self, l, r, s, low):
        """valid whenever low <= s_c <= s"""
        h = np.minimum(self.harris2(l, r, low), cdiv(self.witness(l, r, s), T // Y))
        if self.near and max(l, r) <= QR and self.n >= 2 * self.m:
            for i in np.nonzero((l * r - low <= ZR) & (s > 0))[0]:
                h[i] = np.minimum(h[i], cdiv(self.witness2(l, r, l * r - int(low[i]), int(s[i])), T // Y))
        return self.total(h)


class Costs:
    """the least bound over the rules"""

    def __init__(self, k, v, N, rules, groups):
        need(0 < len(rules) <= 20, "rules")
        self.rules = [Rule(k, v, N, t, y, groups) for t, y in rules]

    def coarse(self, l, r):
        return np.min([R.total(R.harris(l, r)) for R in self.rules], 0)

    def cost(self, l, r, s, low=None):
        """bounds for Pr[B_c], scale Z, valid whenever low <= s_c <= s; l, r >= 1"""
        return np.min([R.cost(l, r, s, s if low is None else low) for R in self.rules], 0)


def rho(k, v, N, C, p, mu, hint, log=None):
    """a number >= cost(l,r,s) - p(l+r) - mu((k-2)s + lr) for all l+r >= (v-1)/(k-1), l+r <= N, 0 <= s <= lr"""
    W = cdiv(factorial(k - 1) ** 2 * Z, factorial(2 * k - 1))
    need(all(type(x) is int for x in (p, mu, hint)) and 0 <= p <= Z and 0 <= mu and mu * (k - 2) <= W and abs(hint) <= Z, "prices")
    dmin, best, cols = cdiv(v - 1, k - 1), hint, 0
    best = max(best, -p * dmin)                                   # colours with l = 0 or r = 0 have cost 0
    for l in range(1, N // 2 + 1):
        r = np.arange(max(l, dmin - l), N - l + 1)
        if not len(r):
            continue
        g = C.coarse(l, r)
        base = p * (l + r) + mu * l * r
        keep = g - mu * (k - 2) * np.minimum(g // W, l * r) - base > best
        for R, G, B in zip(r[keep].tolist(), g[keep].tolist(), base[keep].tolist()):
            s0 = max(0, (best + B) // (W - mu * (k - 2)) if W > mu * (k - 2) else l * R)       # below s0: s W - ... <= best
            s1 = min(l * R, (G - B - best) // (mu * (k - 2)) + 1) if mu else l * R             # above s1: G - ... <= best
            # a block a..b is hopeless if cost(b, low=a) - B - mu(k-2)a <= best
            if s0 > s1:
                continue
            a, e = np.array([s0]), np.array([s1])
            for h in (64, 8, 1):
                n = (e - a) // h + 1
                st = np.repeat(a - h * (np.cumsum(n) - n), n) + h * np.arange(n.sum()) if len(a) else a
                en = np.minimum(st + h - 1, np.repeat(e, n))
                f = C.cost(l, R, en, st) - B - mu * (k - 2) * st
                cols += len(st)
                a, e = st[f > best], en[f > best]
                if not len(a):
                    break
            else:
                i = int(f.argmax())
                if log is not None:
                    log.append((int(f[i]), l, R, int(st[i])))
                best = max(best, int(f[i]))
    return best, cols


def palette(k, N, c, groups):
    """bound for sum_c Pr[B_c], scale Z"""
    v, p, mu = c['v'], c['p'], c['mu']
    C = Costs(k, v, N, c['rules'], groups)
    q, cols = rho(k, v, N, C, p, mu, c['rho'])
    return v * q + p * k * N + mu * ((k - 1) * (N * N // 4) + N // 2), cols


def job(a):
    k, N, c, groups = a
    t = time.time()
    w, cols = palette(k, N, c, groups)
    return c['v'], w, cols, time.time() - t


def check_file(name, procs=1):
    d = json.load(open(name))
    k, N = d['k'], d['N']
    need(type(k) is int and type(N) is int and 4 <= k <= 8 and 2 * k <= N <= 700, "k, N")
    vs, certs, worst, t0 = open_palettes(k, N), {c['v']: c for c in d['palettes']}, (0, 0), time.time()
    need(all(v in certs for v in vs), "missing palette")
    print(f'k = {k}, N = {N}: open palettes {vs[0]}..{vs[-1]} ({len(vs)} of them)')
    xs, ns = d['times'], range(k - 1, d['n_max'] + 1)                                    # tables of the recursion
    need(type(xs) is list and all(type(x) is int and 0 < x < T for x in xs) and d['n_max'] <= 63, "times")
    exe, exo = compile_rec(k - 1), compile_rec(k - 1, 'ovrec')
    with Pool(procs) as P:
        for n, tab in P.imap_unordered(recursion, [(exe, n, xs) for n in reversed(ns)], chunksize=1):
            REC[n] = tab
        for n, tab in P.imap_unordered(improve, [(exo, k - 1, n, REC[n]) for n in ns if n in d['improve']], chunksize=1):
            REC[n] = tab
    print(f'recursion for {ns[0]}..{ns[-1]} colours done ({time.time() - t0:.0f} s)', flush=True)
    with Pool(procs) as P:                                                              # forked now, so it sees REC
        for v, w, cols, t in P.imap(job, [(k, N, certs[v], d['groups']) for v in vs]):
            need(w < Z, "palette not closed", v, w / Z)
            worst = max(worst, (w, v)); print(f"  v = {v}: {w / Z:.6f} ({t:.0f} s)", flush=True)
    print(f'worst value < {cdiv(worst[0] * 10 ** 6, Z) / 10 ** 6:.6f} at v = {worst[1]}   ({time.time() - t0:.0f} s, {procs} processes)')
    print(f'PROVED: n({k}) >= {N + 1}', flush=True)


if __name__ == "__main__":
    if sys.flags.optimize:
        raise SystemExit("do not run with -O")
    check_file(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1)
