#!/usr/bin/env python3
"""Exact check of the certificates used in note.md.

    python3 check.py                     k = 5 (about 75 seconds)
    python3 check.py cert_k6.json        k = 6 (about three minutes)
    python3 check.py cert_k5.json 23     some palettes only (no conclusion is printed)

A file for (k, N) shows that no jam of k-lists has at most N lists, so n(k) >= N+1.
"""
import json
import os
import sys
import time
from math import comb, factorial

import numpy as np

from bounds import NT, S, Colour, Refused, cdiv, need
from cells import M, columns, test


def ints(xs, lo, hi):
    need(type(xs) is list and all(type(x) is int and lo <= x <= hi for x in xs), "integer list")
    return xs


def open_palettes(k, N):
    """palettes not closed by a uniform floor(v/2)-subset, the pair count or the degree sum"""
    first = 2 * k
    while N * (comb(first - k, first // 2 - k) + comb(first - k, first // 2)) < 2 * comb(first, first // 2):
        first += 1
    top = 2 * k * (k - 1)
    while top * (top - 1) <= k * (k - 1) * N:       # quadratic in v: false from here on
        top += 1
    return [v for v in range(first, top) if v * (v - 1) <= k * (k - 1) * N and v * cdiv(v - 1, k - 1) <= k * N]


def least_side(k, N):
    """least |L| with |L|(N-|L|) >= (2k-1)!/(k-1)!^2"""
    return next(L for L in range(1, N) if L * (N - L) * factorial(k - 1) ** 2 >= factorial(2 * k - 1))


def check_palette(k, N, v, cert, low):
    need(cert['v'] == v, "palette")
    colour = Colour(k, v - 1, N - low)
    windows = [ints(y, 0, 10 ** 6) for y in cert['windows']]
    need(windows and all(len(y) == NT + 1 for y in windows), "windows")
    G = colour.coarse(windows)
    big, both = ints(cert['box'], 0, 200)
    bs = tuple(ints(cert['b'], 1, 60))
    blo, bhi = ints(cert['b_range'], 0, 200)
    extra = {}
    for l, r, ys in cert['weights']:
        need(1 <= l <= r and (l, r) not in extra, "weights")
        extra[l, r] = [ints(y, 0, 10 ** 6) for y in ys]
    dmin, fine = cdiv(v - 1, k - 1), {}
    for l in range(1, N - low + 1):
        for r in range(l, N - low + 1):
            if (l, r) not in extra and not (r < big and dmin <= l + r <= both):
                continue
            f = np.full(l * r + 1, G[l, r])
            use = bs if blo <= l and r <= bhi else ()
            for y in windows + extra.get((l, r), []):
                f = np.minimum(f, colour.cost(l, r, use, y))
            fine[l, r] = fine[r, l] = f
    prices = {L: p for L, p in cert['prices']}
    worst = 0
    for L in range(low, N // 2 + 1):
        need(L in prices, "missing split", v, L)
        tot = test(k, v, L, N - L, columns(k, v, L, N - L, G, fine), ints(prices[L], -10 ** 14, 10 ** 14))
        need(tot < S * M, "split not closed", v, L, tot / (S * M))
        worst = max(worst, tot)
    return worst


def check_file(name, pick=()):
    data = json.load(open(name))
    k, N = data['k'], data['N']
    need(type(k) is int and type(N) is int and 3 <= k <= 8 and 2 * k <= N <= 300, "k, N")
    need(2 ** k < N < comb(2 * k, k), "N outside the range of this program")      # palettes below 2k are then closed
    vs, low = open_palettes(k, N), least_side(k, N)
    certs = {c['v']: c for c in data['palettes']}
    print(f'k = {k}, N = {N}: palettes {vs[0]}..{vs[-1]}, |L| from {low} to {N // 2}')
    t = time.time()
    for v in vs:
        if pick and v not in pick:
            continue
        need(v in certs, "missing palette", v)
        w = check_palette(k, N, v, {**data['common'], **certs[v]}, low)
        print(f'  v = {v}: closed, worst value < {cdiv(w * 10 ** 6, S * M) / 10 ** 6:.6f}   ({time.time() - t:.0f} s)', flush=True)
    print(f'PROVED: n({k}) >= {N + 1}' if not pick else 'only some palettes were checked')


if __name__ == "__main__":
    if sys.flags.optimize:
        raise SystemExit("do not run with -O")
    here = os.path.dirname(os.path.abspath(__file__))
    names = [a for a in sys.argv[1:] if not a.isdigit()] or [os.path.join(here, 'cert_k5.json')]
    for f in names:
        check_file(f, [int(a) for a in sys.argv[1:] if a.isdigit()])
