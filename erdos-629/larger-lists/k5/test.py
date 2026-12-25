"""The bounds of check.py against exact enumeration on random links: python3 test.py [count]"""
import os, random, subprocess, sys, tempfile
from fractions import Fraction as F
from math import comb
import numpy as np
import check as ck
random.seed(5); here = os.path.dirname(os.path.abspath(__file__))
exe = tempfile.mkdtemp() + '/linkrec'
subprocess.run(['gcc', '-O3', '-march=native', '-o', exe, here + '/linkrec.c'], check=True)
TOP, memo = 7, {}
def costs(n):
    if n not in memo:
        K = (n + 2) // 2; x, w = np.polynomial.legendre.leggauss(K)
        t = [int(round((z + 1) / 2 * ck.T)) for z in x]; y = [int(np.ceil(z / 2 * ck.Y)) for z in w]
        for i in range(K // 2): t[K - 1 - i] = ck.T - t[i]
        if K % 2: t[K // 2] = ck.T // 2
        pairs = [[l, r] for l in range(1, TOP + 1) for r in range(l, TOP + 1) if (l * r) % 3]          # the others by Lemma 2
        memo[n] = t, ck.Costs(exe, n + 1, TOP, t, y, ck.recursion(exe, n, t, pairs))
    return memo[n]
def links(n, l, r, mode):
    lab = list(range(n)); row = lambda p: sum(1 << x for x in random.sample(p, 4))
    if mode == 0: return [row(lab) for _ in range(l)], [row(lab) for _ in range(r)]
    if mode == 1: return [row(lab[:n // 2]) for _ in range(l)], [row(lab[n // 2:]) for _ in range(r)]
    deck, rows = [], []                                    # mode 2: as even as possible
    while len(rows) < l + r:
        x = []
        while len(x) < 4:
            if not deck: deck = random.sample(lab, n)
            z = deck.pop()
            if z not in x: x.append(z)
        rows.append(sum(1 << i for i in x))
    return rows[:l], rows[l:]
bad, top, cnt = 0, dict(H=0., A=0., cost=0.), int(sys.argv[1]) if len(sys.argv) > 1 else 200
for it in range(cnt):
    n = random.randint(8, 13); l, r = random.randint(1, TOP), random.randint(1, TOP); L, R = links(n, l, r, it % 3)
    s = sum(a & b == 0 for a in L for b in R); t, C = costs(n)
    E = np.arange(1 << n); hit = np.any([E & a == a for a in L], 0) & np.any([E & b == 0 for b in R], 0)
    c = [int(x) for x in np.bincount(np.array([bin(e).count('1') for e in range(1 << n)])[hit], minlength=n + 1)]
    H, A = C.H[l, r], C.witness(l, r, np.array([s]))[0]
    for i, x in enumerate(t):
        ex = F(sum(q * x ** j * (ck.T - x) ** (n - j) for j, q in enumerate(c)), ck.T ** n)
        for name, b in (('H', H[i]), ('A', A[i])):
            if ex: top[name] = max(top[name], float(ex * ck.E / int(b))); bad += ex * ck.E > int(b)
    ex, b = sum(F(q, comb(n, j) * (n + 1)) for j, q in enumerate(c)), int(C.cost(l, r, np.array([s]))[0])
    if ex: top['cost'] = max(top['cost'], float(ex * ck.Z / b)); bad += ex * ck.Z > b
print(cnt, 'links, violations', int(bad), ', largest exact/bound: recursion %.6f, Lemma 3 %.6f, cost %.6f' % (top['H'], top['A'], top['cost']))
