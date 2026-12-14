# Mixed extension law (type954).  Colour x with l left / r right lists; base = kL distinct left + kR distinct right tails.
# Rows (b; s; w): x red iff b = 1; Z = union of uniform s_i-subsets of point groups.  NO hard constraints:
#   E = Lo*p_out + Ro*p_in + sum_{left base A_j} Pr[b=0, A_j cap Z = 0] + sum_{right base B_j} Pr[b=1, B_j in Z]
#       + (l-kL)*m3 + (r-kR)*c3,      m3 = max_t Pr[b=0, t cap Z = 0], c3 = max_t Pr[b=1, t in Z]  (t over 3-sets).
# Every list through x is counted once at an exact upper bound of its failure probability (union bound, Lemma 2.3).
import os
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, itertools, math
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cells'))
import ext16
from ext16 import profiles, groups, fmats, U

def tailprob(sizes, masks, j, S, inside):
    """float Pr[tail j misses Z] (inside=False) or Pr[tail j in Z] (inside=True) for each row profile S."""
    out = np.ones(len(S))
    for i, (g, m) in enumerate(zip(sizes, masks)):
        if (m >> j) & 1:
            a = g  # the whole group lies in the tail (groups = equal type)
            if inside: out *= np.array([math.comb(s, a) / math.comb(g, a) for s in S[:, i]])
            else: out *= np.array([math.comb(g - s, a) / math.comb(g, a) for s in S[:, i]])
    return out

def solve(ty, kL, kR, l, r, Lo, Ro, SC=10 ** 9, method='highs-ipm', zr=None):
    from scipy.optimize import linprog
    masks, sizes = groups(ty)
    S = np.array(list(itertools.product(*[range(g + 1) for g in sizes])), dtype=np.int64)
    if zr is not None: S = S[(S.sum(axis=1) >= zr[0]) & (S.sum(axis=1) <= zr[1])]
    n = len(S); nv = 2 * n
    Z = lambda a, b: np.zeros((a, b))
    Cin = fmats(sizes, S, 4, True); Cout = fmats(sizes, S, 4, False)
    Cin = np.hstack([Cin, Cin]); Cout = np.hstack([Cout, Cout])
    rows = [np.hstack([Cout, -np.ones((len(Cout), 1)), Z(len(Cout), 3)]),
            np.hstack([Cin, Z(len(Cin), 1), -np.ones((len(Cin), 1)), Z(len(Cin), 2)])]
    if l > kL:
        M3 = fmats(sizes, S, 3, False)
        rows.append(np.hstack([M3, Z(len(M3), n), Z(len(M3), 2), -np.ones((len(M3), 1)), Z(len(M3), 1)]))
    if r > kR:
        C3 = fmats(sizes, S, 3, True)
        rows.append(np.hstack([Z(len(C3), n), C3, Z(len(C3), 3), -np.ones((len(C3), 1))]))
    A = np.vstack(rows)
    lin = np.zeros(nv)
    for j in range(kL): lin[:n] += tailprob(sizes, masks, j, S, False)
    for j in range(kL, kL + kR): lin[n:] += tailprob(sizes, masks, j, S, True)
    c = np.r_[lin, Lo, Ro, l - kL, r - kR]
    res = linprog(c, A_ub=A, b_ub=np.zeros(len(A)), A_eq=np.r_[np.ones(nv), 0, 0, 0, 0][None, :], b_eq=[1.0],
                  bounds=[(0, None)] * (nv + 4), method=method)
    x = res.x
    law = [[0] + [int(v) for v in s] + [int(round(w * SC))] for s, w in zip(S, x[:n]) if round(w * SC) > 0]
    law += [[1] + [int(v) for v in s] + [int(round(w * SC))] for s, w in zip(S, x[n:]) if round(w * SC) > 0]
    return dict(types=list(ty), masks=masks, sizes=sizes, rows=law, lp=res.fun)

def exact(law, kL, kR, l, r, Lo, Ro):
    """EXACT value E (Fraction) of a mixed law, from the definitions.  Raises on any invalidity."""
    ty = tuple(sorted(law['types']))
    masks, sizes = groups(ty)
    assert list(masks) == list(law['masks']) and list(sizes) == list(law['sizes'])
    assert sum(sizes) == U and all(0 <= m < (1 << (kL + kR)) for m in masks) and len(set(masks)) == len(masks)
    for j in range(kL + kR): assert sum(g for g, m in zip(sizes, masks) if (m >> j) & 1) == 3
    G = len(sizes); seen = set(); B = []; Sm = []; W = []
    for row in law['rows']:
        assert len(row) == G + 2
        b, s, w = row[0], row[1:-1], row[-1]
        assert b in (0, 1) and type(w) is int and w > 0 and all(type(v) is int and 0 <= v <= g for v, g in zip(s, sizes))
        assert (b, tuple(s)) not in seen; seen.add((b, tuple(s)))
        B.append(b); Sm.append(s); W.append(w)
    D = sum(W); W = np.array(W, dtype=np.int64); B = np.array(B); Sm = np.array(Sm, dtype=np.int64).reshape(len(W), G)
    assert D * 1365 < 2 ** 62
    def mx(rr, inside, bsel):
        P = profiles(sizes, rr); Pa = np.array(P, dtype=np.int64).reshape(len(P), G)
        M = np.ones((len(P), len(W)), dtype=np.int64)
        for i, g in enumerate(sizes):
            tb = np.array([[(math.comb(si, ti) if inside else math.comb(g - si, ti)) for ti in range(5)] for si in range(g + 1)], dtype=np.int64)
            M *= tb[Sm[:, i]][:, Pa[:, i]].T
        w = W if bsel is None else W * (B == bsel)
        num = M @ w; best = Fr(0)
        for t, nn in zip(P, num.tolist()):
            v = Fr(int(nn), math.prod(math.comb(g, ti) for g, ti in zip(sizes, t)) * D)
            if v > best: best = v
        return best
    def tail(j, inside, bsel):
        tot = Fr(0)
        for b, s, w in zip(B.tolist(), Sm.tolist(), W.tolist()):
            if b != bsel: continue
            v = Fr(w)
            for g, m, si in zip(sizes, masks, s):
                if (m >> j) & 1: v *= Fr(math.comb(si, g) if inside else math.comb(g - si, g), math.comb(g, g))
            tot += v
        return tot / D
    pout = mx(4, False, None); pin = mx(4, True, None)
    m3 = mx(3, False, 0) if l > kL else Fr(0)
    c3 = mx(3, True, 1) if r > kR else Fr(0)
    E = Lo * pout + Ro * pin + (l - kL) * m3 + (r - kR) * c3
    for j in range(kL): E += tail(j, False, 0)
    for j in range(kL, kL + kR): E += tail(j, True, 1)
    return E
