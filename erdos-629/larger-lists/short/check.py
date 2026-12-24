#!/usr/bin/env python3
"""Exact check of the short bounds (Section 3 of ../note.md): n(6) >= 118, n(7) >= 243, n(8) >= 503.
Usage: python3 check.py          Python 3.9 or later (standard library) and gcc."""
import os, subprocess, tempfile
from fractions import Fraction as F
from math import comb, lcm

S = 1 << 62
CASES = [(6, 117, 4000, "0.1468"), (7, 242, 4000, "0.1778"), (8, 502, 4000, "0.172")]   # k, N, cells, mu*4^(k-1)


def need(cond, what):
    if not cond:
        raise RuntimeError("check failed: " + what)


def averages(k, M):
    """for each cell: floor(S*average of 1-t^(k-1)), ceil(S*average of (t(1-t))^(k-1))"""
    n = 2 * k - 1
    D = lcm(*[k + j for j in range(k)])
    co = [(k + j, (-1) ** j * comb(k - 1, j) * (D // (k + j))) for j in range(k)]
    P = [sum(c * i ** e * M ** (n - e) for e, c in co) for i in range(M + 1)]        # D*M^n * integral from 0 to i/M
    for i in range(M):
        up = -((-S * ((i + 1) ** k - i ** k)) // (k * M ** (k - 1)))
        yield S - up, max(1, -((-S * (P[i + 1] - P[i]) * M) // (D * M ** n)))


def first_moment(k, N, v):
    """least bound for the expected number of failing lists, over uniform s-subsets of v colours"""
    best = None
    for s in range(v + 1):
        a = F(comb(v - k, s), comb(v, s))
        b = F(comb(v - k, s - k), comb(v, s)) if s >= k else F(0)
        x = max(N * b, F(N, 2) * (a + b))
        best = x if best is None else min(best, x)
    return best


def run(exe, k, N, M, mu):
    m = int(F(mu) * M * S / 4 ** (k - 1))
    data = "\n".join("%d %d" % x for x in averages(k, M))
    out = subprocess.run([exe, str(N), str(M), str(m)], input=data, capture_output=True, text=True, check=True).stdout.split()
    need(len(out) == N + 1, "output of psi")
    Q, worst, at = [int(x) for x in out], F(0), None
    v = 2 * k - 1
    while v * (v - 1) <= k * (k - 1) * N:
        dmin = -(-(v - 1) // (k - 1))
        if v * dmin <= k * N:
            val = first_moment(k, N, v)
            if val >= 1:
                hull = []                       # slope alpha from the upper hull at kN/v; any alpha >= 0 is allowed
                for d in range(dmin, N + 1):
                    while len(hull) > 1 and (Q[hull[-1]] - Q[hull[-2]]) * (d - hull[-1]) <= (Q[d] - Q[hull[-1]]) * (hull[-1] - hull[-2]):
                        hull.pop()
                    hull.append(d)
                alpha = F(0)
                for a, b in zip(hull, hull[1:]):
                    if a <= F(k * N, v) < b:
                        alpha = max(F(0), F(Q[b] - Q[a], b - a))
                gamma = max(Q[d] - alpha * d for d in range(dmin, N + 1))
                val = (m * (N * N // 4) + alpha * k * N + v * gamma) / (M * S)
            need(val < 1, "k = %d, v = %d: %f" % (k, v, float(val)))
            if val > worst:
                worst, at = val, v
        v += 1
    print("n(%d) >= %d   (all palettes %d..%d closed, worst value %.6f at v = %d)" % (k, N + 1, 2 * k - 1, v - 1, float(worst), at), flush=True)


here = os.path.dirname(os.path.abspath(__file__))
with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp, "psi")
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(here, "psi.c")], check=True)
    for case in CASES:
        run(exe, *case)
print("ALL OK")
