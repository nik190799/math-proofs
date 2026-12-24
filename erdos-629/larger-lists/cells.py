"""The linear test for one palette and one split |L|, |R| (note.md, Section 4).  Exact integers."""
from math import comb, factorial

import numpy as np

from bounds import S, need

M = 10 ** 6            # extra scale for the prices
LIMIT = 10 ** 17       # bound for every entry handled as int64


def pair_cost(k):
    """integral of (t(1-t))^(k-1): cost of one pair, rounded down and up on the scale S"""
    a, b = factorial(k - 1) ** 2 * S, factorial(2 * k - 1)
    return a // b, -((-a) // b)


def columns(k, v, L, R, G, fine):
    """all colour types: cost, l, r, s.  G: bound without s; fine[l, r]: list of costs for s = 0..lr"""
    dmin = -(-(v - 1) // (k - 1))
    l, r = np.meshgrid(range(L + 1), range(R + 1), indexing='ij')
    ok = l + r >= dmin
    for a, b in fine:
        if a <= L and b <= R:
            ok[a, b] = False
    l, r = l[ok], r[ok]
    g = G[l, r]
    parts = [(g, l, r, g // pair_cost(k)[1])]
    for (a, b), f in fine.items():
        if a <= L and b <= R and a + b >= dmin:
            n = len(f)
            parts.append((f, np.full(n, a), np.full(n, b), np.arange(n)))
    return [np.concatenate(x) for x in zip(*parts)]


def test(k, v, L, R, cols, prices):
    """bound for the total cost on the scale S*M; prices for l, r, and for (k-2)s + lr"""
    p, q, mu = prices
    need(all(type(x) is int and abs(x) <= 10 ** 14 for x in prices), "price")
    need(0 <= mu * (k - 2) <= pair_cost(k)[0] * M, "price of pairs")
    cost, l, r, s = cols
    w = (k - 2) * s + l * r
    need(int(cost.max()) <= 2 * S and abs(p) * int(l.max()) + abs(q) * int(r.max()) + mu * int(w.max()) <= LIMIT, "size")
    eps = int((cost * M - p * l - q * r - mu * w).max())
    return v * eps + k * L * p + k * R * q + mu * ((k - 1) * L * R + min(L, R))
