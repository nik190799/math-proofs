# Extension laws at n = 16, |U| = 15, N = 32 (cells).  Base = kL distinct LEFT tails and kR distinct RIGHT tails of a colour x
# with l left / r right lists (l >= kL, r >= kR); outside: Lo left, Ro right 4-subsets of U.
# Group law rows (b; s; w): x red iff b = 1, Z = union of uniform s_i-subsets of the point groups (groups = points of equal
# type, type = set of base tails containing the point; group 0 = points in no base tail, if any).
#   b = 0 rows must meet every left base tail; b = 1 rows must not contain any right base tail.
#   E = Lo*p_out + Ro*p_in + (l-kL)*m3 + (r-kR)*c3, where
#   p_out = max_S Pr[S cap Z = 0], p_in = max_S Pr[S in Z] (4-sets S), m3 = max_t Pr[b=0, t cap Z = 0], c3 = max_t Pr[b=1, t in Z].
import os
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, itertools, math
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
U = 15
_H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(_H, '..', '..', 'lib')); sys.path.insert(0, os.path.join(_H, '..', 'tables'))

def profiles(sizes, r):
    out = []
    def rec(i, left, cur):
        if i == len(sizes):
            if left == 0: out.append(tuple(cur))
            return
        for t in range(min(left, sizes[i]) + 1): rec(i + 1, left - t, cur + [t])
    rec(0, r, []); return out

def groups(ty):
    cnt = Counter(ty); free = U - len(ty)
    masks = sorted(cnt); sizes = [cnt[m] for m in masks]
    if free: masks = [0] + masks; sizes = [free] + sizes
    return masks, sizes

def census(kL, kR):
    """classes (sorted type tuples) of kL distinct left + kR distinct right triples in U points; completeness checked by count."""
    import sided16 as VN
    if kL + kR == 0: return [()]
    fam = [0] * kL + [1] * kR
    if kR == 0:
        import core32 as V
        cl = sorted(tuple(sorted(t)) for t in V.nobit_classes(kL, U))
    else:
        import census18 as C18
        C18.M = U
        cl = sorted(tuple(sorted(t)) for t in C18.census(fam, VN.perm_group(fam)))
    VN.census_count_check(cl, fam, U)
    return cl

def valid_rows(masks, sizes, kL, kR):
    S = np.array(list(itertools.product(*[range(g + 1) for g in sizes])), dtype=np.int64)
    ok0 = np.ones(len(S), bool); ok1 = np.ones(len(S), bool)
    full = np.array(sizes, dtype=np.int64)
    for j in range(kL):
        cols = [i for i, m in enumerate(masks) if (m >> j) & 1]
        ok0 &= (S[:, cols] > 0).any(axis=1)
    for j in range(kL, kL + kR):
        cols = [i for i, m in enumerate(masks) if (m >> j) & 1]
        ok1 &= (S[:, cols] < full[cols]).any(axis=1)
    return S[ok0], S[ok1]

def fmats(sizes, S, r, inside):
    P = np.array(profiles(sizes, r)); M = np.ones((len(P), len(S)))
    for i, g in enumerate(sizes):
        tb = np.array([[((math.comb(s, t) if inside else math.comb(g - s, t)) / math.comb(g, t)) if t <= g else 0.0
                        for t in range(5)] for s in range(g + 1)])
        M *= tb[S[:, i]][:, P[:, i]].T
    return M

def solve(ty, kL, kR, l, r, Lo, Ro, SC=10 ** 9):
    """float LP (generator only), returns a law dict with integer weights."""
    from scipy.optimize import linprog
    masks, sizes = groups(ty)
    S0, S1 = valid_rows(masks, sizes, kL, kR)
    n0, n1 = len(S0), len(S1); nv = n0 + n1
    Z = lambda n, m: np.zeros((n, m))
    Cin = np.hstack([fmats(sizes, S0, 4, True), fmats(sizes, S1, 4, True)])
    Cout = np.hstack([fmats(sizes, S0, 4, False), fmats(sizes, S1, 4, False)])
    rows = [np.hstack([Cout, -np.ones((len(Cout), 1)), Z(len(Cout), 3)]),
            np.hstack([Cin, Z(len(Cin), 1), -np.ones((len(Cin), 1)), Z(len(Cin), 2)])]
    if l > kL:
        M3 = fmats(sizes, S0, 3, False)
        rows.append(np.hstack([M3, Z(len(M3), n1), Z(len(M3), 2), -np.ones((len(M3), 1)), Z(len(M3), 1)]))
    if r > kR:
        C3 = fmats(sizes, S1, 3, True)
        rows.append(np.hstack([Z(len(C3), n0), C3, Z(len(C3), 3), -np.ones((len(C3), 1))]))
    A = np.vstack(rows)
    c = np.r_[np.zeros(nv), Lo, Ro, l - kL, r - kR]
    res = linprog(c, A_ub=A, b_ub=np.zeros(len(A)), A_eq=np.r_[np.ones(nv), 0, 0, 0, 0][None, :], b_eq=[1.0],
                  bounds=[(0, None)] * (nv + 4), method='highs')
    x = res.x
    law = [[0] + [int(v) for v in s] + [int(round(w * SC))] for s, w in zip(S0, x[:n0]) if round(w * SC) > 0]
    law += [[1] + [int(v) for v in s] + [int(round(w * SC))] for s, w in zip(S1, x[n0:nv]) if round(w * SC) > 0]
    return dict(types=list(ty), masks=masks, sizes=sizes, rows=law, lp=res.fun)

def exact(law, kL, kR, l, r, Lo, Ro):
    """EXACT check of one law from the definitions; returns E (Fraction).  Raises on any invalidity."""
    ty = tuple(sorted(law['types']))
    masks, sizes = groups(ty)
    assert list(masks) == list(law['masks']) and list(sizes) == list(law['sizes'])
    assert sum(sizes) == U and all(m < (1 << (kL + kR)) for m in masks)
    for j in range(kL + kR): assert sum(g for g, m in zip(sizes, masks) if (m >> j) & 1) == 3
    G = len(sizes); seen = set(); B = []; Sm = []; W = []
    for row in law['rows']:
        assert len(row) == G + 2
        b, s, w = row[0], row[1:-1], row[-1]
        assert b in (0, 1) and type(w) is int and w > 0 and all(type(x) is int and 0 <= x <= g for x, g in zip(s, sizes))
        assert (b, tuple(s)) not in seen; seen.add((b, tuple(s)))
        if b == 0:
            for j in range(kL): assert any(x > 0 for x, m in zip(s, masks) if (m >> j) & 1), 'b=0 row misses a left base tail'
        else:
            for j in range(kL, kL + kR): assert any(x < g for x, g, m in zip(s, sizes, masks) if (m >> j) & 1), 'b=1 row contains a right base tail'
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
        num = M @ w
        best = Fr(0)
        for t, n in zip(P, num.tolist()):
            v = Fr(int(n), math.prod(math.comb(g, ti) for g, ti in zip(sizes, t)) * D)
            if v > best: best = v
        return best
    pout = mx(4, False, None); pin = mx(4, True, None)
    m3 = mx(3, False, 0) if l > kL else Fr(0)
    c3 = mx(3, True, 1) if r > kR else Fr(0)
    return Lo * pout + Ro * pin + (l - kL) * m3 + (r - kR) * c3
