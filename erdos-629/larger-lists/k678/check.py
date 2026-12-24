#!/usr/bin/env python3
"""Exact check of the certificates cert_k6.json, cert_k7.json, cert_k8.json (proof: Section 8 of ../note.md).

    python3 check.py cert_k7.json [processes]       last line: PROVED: n(7) >= ...

Integers only.  A file for (k, N) shows that no jam of k-lists has at most N lists.
From the file come only: nodes and weights in t, the prices p, mu, and a hint rho (used to skip hopeless columns).
"""
import json, sys, time
from itertools import product
from math import comb, factorial
from multiprocessing import Pool

import numpy as np

T = 10 ** 12          # scale of the nodes t and of the tables
Y = 10 ** 9           # scale of the weights and of the costs per node
Z = 10 ** 12          # scale of cost, p, mu, rho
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


def none_table(m, n, x, Q, groups):
    """Lemma 7: lower bounds (scale BIG) for the probability that none of q tails among n colours lies in E, q = 0..Q,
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
    out = [BIG]
    for q in range(1, Q + 1):
        best = out_pow(opts[1][0], q)
        for g, (base, lam) in opts.items():
            e = q % g
            if 1 < g <= q and (e == 0 or e in opts):
                rest, la = opts[e] if e else (BIG, lam)
                K = cdiv(least_overlap(n, m * q) * (q // g * comb(g, 2) + comb(e, 2)), comb(q, 2))
                best = max(best, out_pow(base, q // g) * rest // BIG * (BIG + min(lam, la) * K) // BIG)
        out.append(min(out[-1], best))
    h = []                                             # lower convex hull
    for q in range(Q + 1):
        while len(h) > 1 and (out[h[-1]] - out[h[-2]]) * (q - h[-1]) >= (out[q] - out[h[-1]]) * (h[-1] - h[-2]):
            h.pop()
        h.append(q)
    for i, j in zip(h, h[1:]):
        for q in range(i + 1, j):
            out[q] = (out[i] * (j - q) + out[j] * (q - i)) // (j - i)
    return out


def out_pow(x, e):
    """x^e rounded down, scale BIG"""
    r = BIG
    for bit in bin(e)[2:]:
        r = r * r // BIG
        if bit == '1':
            r = r * x // BIG
    return r


class Side:
    """tables for one side: tails lie in E with probability a = t^m, the opposite ones miss E with probability b"""

    def __init__(self, k, v, t, N, groups):
        m, n = k - 1, v - 1
        up, lo = lambda x, s: np.array([cdiv(z * s, BIG) for z in x], dtype=np.int64), lambda x, s: np.array([z * s // BIG for z in x], dtype=np.int64)
        au, al = [cdiv(x ** m * BIG, T ** m) for x in t], [x ** m * BIG // T ** m for x in t]
        bu = [cdiv((T - x) ** m * BIG, T ** m) for x in t]
        a2u, a2l = [cdiv(z * z, BIG) for z in au], [z * z // BIG for z in al]
        self.ab = up([cdiv(x * y, BIG) for x, y in zip(au, bu)], T)
        out = list(zip(*[none_table(m, n, T - x, N, groups) for x in t]))             # opposite tails among n colours
        inn = list(zip(*[none_table(m, n - m, T - x, N, groups) for x in t]))         # among n - m colours
        self.hit = np.array([up([BIG - z for z in r], Y) for r in out])                # scale Y
        self.A = np.array([up([cdiv(a * (BIG - z), BIG) for a, z in zip(au, r)], T) for r in inn])     # a U(x), up
        self.Eu = np.array([up([cdiv(a * z, BIG) for a, z in zip(a2u, r)], T) for r in inn])           # a^2 (1-U(x))
        self.El = np.array([lo([a * z // BIG for a, z in zip(a2l, r)], T) for r in inn])

    def bound(self, l, r, s):
        """[s, node]: Lemma 6, summed over the l lists of this side; scale T"""
        x = np.arange(r + 1)
        A = self.A[x]
        phi = l * A - (l - 1) * (self.El[r - x] - self.Eu[x])                          # l * phi(x)
        phi = np.maximum.accumulate(phi, 0)                                            # so the bound does not decrease in s
        x0, rem = np.divmod(s, l)
        x1 = np.minimum(x0 + 1, r)
        return cdiv((l - rem)[:, None] * phi[x0] + rem[:, None] * phi[x1], l)


class Rule:
    """one quadrature rule: Pr[B_c] <= sum_i y_i H(t_i) + defect"""

    def __init__(self, k, v, N, t, y, groups):
        need(type(t) is list and type(y) is list and 0 < len(t) == len(y) <= 200, "nodes")
        need(all(type(x) is int and 0 < x < T for x in t) and all(type(x) is int and 0 <= x <= Y for x in y), "nodes")
        need(sum(y) <= 2 * Y and k <= 8 and N <= 700, "sizes")
        need(groups in ([], [2, 3, 4]), "groups")                 # [] : plain Harris product, no Lemma 7
        self.y = np.array(y, dtype=np.int64)
        self.left, self.right = Side(k, v, t, N, groups), Side(k, v, [T - x for x in t], N, groups)
        self.defect = defect(v - 1, t, y)

    def total(self, per_node):                     # entries <= Y, weights sum to <= 2Y: at most 2*10^18
        return cdiv(per_node @ self.y, Y * Y // Z) + self.defect

    def harris(self, l, r):
        """r may be an array"""
        return cdiv(self.right.hit[l] * self.left.hit[r], Y)

    def cost(self, l, r, s):
        b = np.minimum(s[:, None] * self.left.ab, np.minimum(self.left.bound(l, r, s), self.right.bound(r, l, s)))
        return self.total(np.maximum(0, np.minimum(self.harris(l, r), cdiv(b, T // Y))))


class Costs:
    """the least bound over the rules"""

    def __init__(self, k, v, N, rules, groups):
        need(0 < len(rules) <= 20, "rules")
        self.rules = [Rule(k, v, N, t, y, groups) for t, y in rules]

    def coarse(self, l, r):
        return np.min([R.total(R.harris(l, r)) for R in self.rules], 0)

    def cost(self, l, r, s):
        """bounds for Pr[B_c], scale Z, for an array s of values, l, r >= 1; nondecreasing in s"""
        return np.min([R.cost(l, r, s) for R in self.rules], 0)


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
            # cost is nondecreasing in s: a block a..b is hopeless if cost(b) - B - mu(k-2)a <= best
            if s0 > s1:
                continue
            a, e = np.array([s0]), np.array([s1])
            for h in (64, 8, 1):
                n = (e - a) // h + 1
                st = np.repeat(a - h * (np.cumsum(n) - n), n) + h * np.arange(n.sum()) if len(a) else a
                en = np.minimum(st + h - 1, np.repeat(e, n))
                f = C.cost(l, R, en) - B - mu * (k - 2) * st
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
    with Pool(procs) as P:
        for v, w, cols, t in P.imap(job, [(k, N, certs[v], d['groups']) for v in vs]):
            need(w < Z, "palette not closed", v, w / Z)
            worst = max(worst, (w, v))
    print(f'worst value < {cdiv(worst[0] * 10 ** 6, Z) / 10 ** 6:.6f} at v = {worst[1]}   ({time.time() - t0:.0f} s, {procs} processes)')
    print(f'PROVED: n({k}) >= {N + 1}', flush=True)


if __name__ == "__main__":
    if sys.flags.optimize:
        raise SystemExit("do not run with -O")
    check_file(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1)
