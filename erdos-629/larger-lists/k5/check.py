#!/usr/bin/env python3
"""Exact check: python3 check.py cert.json [processes]          last line: PROVED: n(5) >= N+1

Every bipartite graph with at most N vertices is 5-choosable.  The proof is in ../note.md; this program does its finite part.
Integers only, every rounding goes to the safe side.  Needs numpy, gcc and linkrec.c (compiled into a temporary folder).
From the certificate come only: nodes and weights of a quadrature rule, the prices p and mu, a starting value rho, and the list
of pairs (l, r) for which the two-sided recursion is run.  Any values are allowed there; bad ones make the test fail.
k = 5, tails are 4-sets among the n = v-1 other colours."""
import json, sys, tempfile, time
from multiprocessing import Pool
import os, subprocess
from math import comb, factorial
import numpy as np

M = 4
T = 10 ** 12          # scale of the nodes t
Y = 10 ** 9           # scale of the quadrature weights
Z = 10 ** 12          # scale of costs and prices
E = 1 << 30           # scale of probabilities at a node (linkrec.c)


class Refused(Exception):
    pass


def need(c, *what):
    if not c: raise Refused(*what)


def cdiv(a, b):
    return -((-a) // b)


def defect(n, t, y):
    """sum over j of max(0, 1/(n+1) - sum_i y_i Pr[Bin(n,t_i) = j]), scale Z"""
    tot, den = 0, Y * T ** n
    for j in range(n + 1):
        tot += max(0, den - (n + 1) * comb(n, j) * sum(w * x ** j * (T - x) ** (n - j) for x, w in zip(t, y)))
    return cdiv(tot * Z, (n + 1) * den)


def recursion(exe, n, t, pairs):
    """{(l, r): bounds at the nodes} from linkrec.c; 0 = that side needs no witness"""
    K, out = len(t), {}
    need(all(type(x) is int and 0 < x < T for x in t) and all(x + z == T for x, z in zip(t, t[::-1])), "nodes")
    need(all(len(p) == 2 and all(type(x) is int and 0 <= x <= 63 for x in p) for p in pairs), "pairs")
    if not pairs: return {}
    parts = [list(range(K))] if K <= 16 else [[*range(8), *range(K - 8, K)], list(range(8, K - 8))]
    for ix in parts:
        q = subprocess.run([exe, str(n), '4'] + [str(t[i]) for i in ix], input='\n'.join('%d %d' % tuple(p) for p in pairs),
                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        need(q.returncode == 0, "linkrec failed", q.returncode)
        rows = [list(map(int, x.split())) for x in q.stdout.splitlines()]
        need(len(rows) == len(pairs), "linkrec output")
        for p, x in zip(pairs, rows):
            need(x[:2] == list(p) and len(x) == 2 + len(ix) and all(0 <= z <= E + 1 for z in x), "linkrec output")
            h = out.setdefault(tuple(p), [E] * K)
            for i, z in zip(ix, x[2:]): h[i] = min(z, E)
    return out


def extend(H, K, top):
    """array [l, r, node] from a table with l <= r: mirror images and Lemma 2 (one tail more or less)"""
    A = np.full((top + 1, top + 1, K), E, dtype=np.int64)
    for (l, r), h in H.items():
        if max(l, r) <= top: A[l, r] = h; A[r, l] = h[::-1]
    for d in range(2, 2 * top + 1):
        for l in range(max(1, d - top), min(top, d - 1) + 1):
            r = d - l
            if r > 1: A[l, r] = np.minimum(A[l, r], cdiv(A[l, r - 1] * r, r - 1))
            if l > 1: A[l, r] = np.minimum(A[l, r], cdiv(A[l - 1, r] * l, l - 1))
    for d in range(2 * top - 1, 1, -1):
        for l in range(max(1, d - top), min(top, d - 1) + 1):
            r = d - l
            if r < top: A[l, r] = np.minimum(A[l, r], A[l, r + 1])
            if l < top: A[l, r] = np.minimum(A[l, r], A[l + 1, r])
    return A


def hull(F):
    """[q, node]: least concave function above F for each node, values rounded up"""
    F = F.copy()
    for u in F.T:
        h = [0]
        for i in range(1, len(u)):
            while len(h) > 1 and (u[h[-1]] - u[h[-2]]) * (i - h[-1]) <= (u[i] - u[h[-1]]) * (h[-1] - h[-2]): h.pop()
            h.append(i)
        for i, j in zip(h, h[1:]):
            x = np.arange(i, j); u[i:j] = u[i] + cdiv((u[j] - u[i]) * (x - i), j - i)
    return F


class Costs:
    """bounds for all colours with l, r <= top; H: table of linkrec.c for pairs l <= r (n or more labels)"""

    def __init__(self, exe, v, top, t, y, H):
        n, K = v - 1, len(t); self.top = top
        need(len(y) == K and all(type(x) is int and 0 <= x <= Y for x in y) and sum(y) <= 2 * Y, "weights")
        self.y, self.defect = np.array(y, dtype=np.int64), defect(n, t, y)
        one = [[0, q] for q in range(1, top + 1)]
        full, inner = (recursion(exe, labels, t, one) for labels in (n, n - M))
        table = lambda R: np.array([[0] * K] + [R[0, q] for q in range(1, top + 1)], dtype=np.int64)
        self.right = np.maximum.accumulate(table(full), 0)                 # [q, node]: some of q right tails misses E
        d = np.diff(hull(np.maximum.accumulate(table(inner), 0)), axis=0)  # the same among n - 4 colours: increments ...
        self.g = np.maximum.accumulate(d[::-1], 0)[::-1]                   # ... made nonincreasing (each one >= the true one)
        self.left, self.f = self.right[:, ::-1], self.g[:, ::-1]           # left tails: t and 1-t change places
        P = np.stack([cdiv(self.left[l][None] * self.right, E) for l in range(top + 1)])
        self.H = np.minimum(P, extend(H, K, top))                          # [l, r, node], does not use s

    def total(self, h):
        """quadrature: h <= 2^30, weights add up to <= 2 10^9, so the sum is < 2^62; result on the scale Z"""
        return cdiv(cdiv(h @ self.y, 1 << 17) * 125, 1 << 10) + self.defect

    def coarse(self, l, r):
        return self.total(self.H[l, r])

    def witness(self, l, r, s):
        """[s, node]: Lemma 3, sum over i = 1..s of f(ceil(i/r)) g(ceil(i/l))"""
        c = np.union1d(l * np.arange(r + 1), r * np.arange(l + 1))         # both factors are constant for c[i] < x <= c[i+1]
        p = cdiv(self.f[c[:-1] // r] * self.g[c[:-1] // l], 1 << 20)       # scale 2^40
        S = np.vstack([np.zeros((1, p.shape[1]), dtype=np.int64), np.cumsum(p * np.diff(c)[:, None], 0)])
        j = np.maximum(np.searchsorted(c, s, 'left') - 1, 0)
        return cdiv(S[j] + (s - c[j])[:, None] * p[j], 1 << 10)

    def cost(self, l, r, s):
        """bounds for an array s of numbers of disjoint pairs; nondecreasing in s"""
        return self.total(np.minimum(self.H[l, r][None], self.witness(l, r, s)))


def first_moment(k, N, v):
    """palette closed by a uniform random s-subset of the colours (|L| <= |R|)"""
    for s in range(v + 1):
        a, b, c = comb(v - k, s), comb(v - k, s - k) if s >= k else 0, comb(v, s)
        if N * b < c and N * (a + b) < 2 * c: return True
    return False


def open_palettes(k, N):
    return [v for v in range(2 * k - 1, k * N) if v * (v - 1) <= k * (k - 1) * N and v * cdiv(v - 1, k - 1) <= k * N and not first_moment(k, N, v)]


def least_side(k, N):
    """|L| |R| W >= 1, so min(|L|, |R|) >= this"""
    return next(L for L in range(1, N) if L * (N - L) * factorial(k - 1) ** 2 >= factorial(2 * k - 1))


def value(k, N, v, p, mu, rh):
    """the test: this must be < Z"""
    return v * rh + p * k * N + mu * ((k - 1) * (N * N // 4) + N // 2)


def rho(k, v, N, C, p, mu, hint, log=None):
    """a number >= cost(l,r,s) - p(l+r) - mu((k-2)s + lr) for all l + r >= (v-1)/(k-1), l + r <= N, l, r <= C.top, 0 <= s <= lr.
    The hint is only a starting value of the maximum: any number is allowed."""
    W, m = cdiv(factorial(k - 1) ** 2 * Z, factorial(2 * k - 1)), mu * (k - 2)
    need(all(type(x) is int for x in (p, mu, hint)) and 0 <= p <= Z and 0 <= m <= W and abs(hint) <= Z, "prices")
    dmin = cdiv(v - 1, k - 1)
    best = max(hint, -p * dmin)                                        # colours with l = 0 or r = 0 have cost 0
    for l in range(1, N // 2 + 1):
        r = np.arange(max(l, dmin - l), min(N - l, C.top) + 1)
        if not len(r): continue
        G = C.coarse(l, r)
        base = p * (l + r) + mu * l * r
        keep = G - m * np.minimum(G // W, l * r) - base > best         # cost <= min(G, s W)
        for R, g, b in zip(r[keep].tolist(), G[keep].tolist(), base[keep].tolist()):
            # s in blocks a..e of 64, 8, 1: the cost is nondecreasing in s, so a block is done if cost(e) - b - m a <= best
            a, e = np.array([0]), np.array([l * R])
            for h in (64, 8, 1):
                a, e = [np.concatenate(x) for x in zip(*[(np.arange(i, j + 1, h), np.minimum(np.arange(i, j + 1, h) + h - 1, j)) for i, j in zip(a.tolist(), e.tolist())])]
                f = C.cost(l, R, e) - b - m * a
                a, e = a[f > best], e[f > best]
                if not len(a): break
            else:
                i = int(f.argmax())
                if log is not None: log.append((int(f[i]), l, R, int(e[int((f[f > best]).argmax())])))
                best = max(best, int(f[i]))
    return best


def job(a):
    exe, N, g = a; z, out, tables = time.time(), [], []
    t, y = g['t'], g['y']
    need(type(t) is list and type(y) is list and 0 < len(t) == len(y) <= 32, "rule")
    for labels, pairs in g['tables']:
        need(type(labels) is int and 8 <= labels <= 63 and all(p[0] >= 1 for p in pairs) and all(p[0] <= p[1] for p in pairs), "table")
        tables.append((labels, recursion(exe, labels, t, pairs)))
    for c in g['palettes']:
        v, H = c['v'], {}
        need(type(v) is int and 13 <= v <= 60, "palette")
        for labels, R in tables:                                       # a link on n labels is also one on more labels
            if labels >= v - 1:
                for p, h in R.items(): H[p] = [min(x) for x in zip(h, H[p])] if p in H else h
        C = Costs(exe, v, N - least_side(5, N), t, y, H)
        out.append((v, value(5, N, v, c['p'], c['mu'], rho(5, v, N, C, c['p'], c['mu'], c['rho'])), time.time() - z))
    return out


def main(name, procs):
    d = json.load(open(name)); N, t0, seen, worst = d['N'], time.time(), set(), (0, 0)
    need(type(N) is int and 40 <= N <= 80, "N")                        # l, r <= 63 in linkrec.c
    vs = open_palettes(5, N)
    print(f'N = {N}: open palettes {vs[0]}..{vs[-1]}, l, r <= {N - least_side(5, N)}', flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, 'linkrec')
        subprocess.run(['gcc', '-O3', '-march=native', '-o', exe, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'linkrec.c')], check=True)
        with Pool(procs) as P:
            for res in P.imap(job, [(exe, N, g) for g in d['groups']], 1):
                for v, w, z in res:
                    need(w < Z, "palette not closed", v, w / Z)
                    print(f'  v = {v}: {w / Z:.6f}  ({z:.0f} s)', flush=True)
                    seen.add(v); worst = max(worst, (w, v))
    need(set(vs) <= seen, "missing palettes", sorted(set(vs) - seen))
    print(f'worst value < {cdiv(worst[0] * 10 ** 6, Z) / 10 ** 6:.6f} at v = {worst[1]}   ({time.time() - t0:.0f} s, {procs} processes)')
    print(f'PROVED: n(5) >= {N + 1}')


if __name__ == "__main__":
    if sys.flags.optimize: raise SystemExit("do not run with -O")
    try: main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    except Refused as e:
        print('REFUSED:', *e.args); sys.exit(1)
