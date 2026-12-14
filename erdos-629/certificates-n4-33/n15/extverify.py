# EXACT verifier for the extension laws (colour c of degree d, a left / d-a right lists, N = 32, |U| = 14).
# A law is a group law on a BASE of k distinct left tails (a census class).  Rows (b; s_1..s_G; w): with prob w/D,
# c is red iff b = 1 and Z = union of independent uniform s_i-subsets of the groups.  Checks:
#   * sizes sum to 14, masks distinct, each base tail has exactly 3 points, canonical form = census class;
#   * every b = 0 row meets every base tail (so the k base left lists never fail);
#   * p   = max over 4-sets S of max(Pr[S in Z], Pr[S cap Z empty])        (outside lists, 32 - d of them)
#     m3  = max over triples t of Pr[b = 0 and t cap Z empty]              (the a - k other left lists)
#     c3  = max over triples t of Pr[b = 1 and t inside Z]                 (the d - a right lists)
#   * E(d, a) = (32-d) p + (a-k) m3 + (d-a) c3 < 1, all in exact rational arithmetic (Lemma 2.3, H empty).
import sys, json, math, pickle
from fractions import Fraction as F
import numpy as np
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lib'))
import core32 as V
from ext15 import profiles

def check(law, k, U=14):
    sizes = law['sizes']; masks = law['masks']; G = len(sizes); D = law['D']
    assert sum(sizes) == U and len(set(masks)) == G and all(g >= 1 for g in sizes)
    for j in range(k):
        assert sum(g for g, m in zip(sizes, masks) if (m >> j) & 1) == 3
    assert all(m < (1 << k) for m in masks)
    types = [m for m, g in zip(masks, sizes) for _ in range(g) if m]
    canon = V.canon_types(types, k, k)
    rows = []
    for r, w in law['rows']:
        r = list(r)
        if len(r) == G: r = [0] + r
        b, s = r[0], r[1:]
        assert b in (0, 1) and type(w) is int and w > 0 and all(0 <= si <= g for si, g in zip(s, sizes))
        if b == 0:
            for j in range(k):
                assert any(si > 0 for si, m in zip(s, masks) if (m >> j) & 1), 'b=0 row misses a base tail'
        rows.append((b, tuple(s), w))
    assert len(set((b, s) for b, s, w in rows)) == len(rows) and sum(w for _, _, w in rows) == D
    W = np.array([w for _, _, w in rows], dtype=np.int64); B = np.array([b for b, _, _ in rows])
    Smat = np.array([s for _, s, _ in rows], dtype=np.int64)
    assert int(W.max()) * 1001 * len(rows) < 2 ** 62
    def mx(r, inside, bsel):
        P = profiles(sizes, r); Pa = np.array(P, dtype=np.int64)
        M = np.ones((len(P), len(rows)), dtype=np.int64)
        for i, g in enumerate(sizes):
            tb = np.array([[(math.comb(si, ti) if inside else math.comb(g - si, ti)) for ti in range(5)] for si in range(g + 1)], dtype=np.int64)
            M *= tb[Smat[:, i]][:, Pa[:, i]].T
        w = W if bsel is None else W * (B == bsel)
        num = M @ w                                   # exact int64 (overflow guard above)
        best = F(0)
        for t, n in zip(P, num.tolist()):
            v = F(int(n), math.prod(math.comb(g, ti) for g, ti in zip(sizes, t)) * D)
            if v > best: best = v
        return best
    p = max(mx(4, True, None), mx(4, False, None))
    m3 = mx(3, False, 0); c3 = mx(3, True, 1)
    return canon, p, m3, c3

def E(d, a, k, p, m3, c3):
    return (32 - d) * p + (a - k) * m3 + (d - a) * c3
