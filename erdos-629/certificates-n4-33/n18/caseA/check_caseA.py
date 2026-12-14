#!/usr/bin/env python3
"""check_caseA.py -- exact check of the n = 18 cell laws for jams of total N <= 32 (two colours of degree 6).

Run: python3 check_caseA.py [processes, default 4]     (reads laws/ next to this file; imports the census routine
matrix_classes from ../../lib/core32.py).

Setting (proof.md section 10).  Type I: core = {x,y,u,v}, {x}+P_i, {y}+Q_j (5x5 meet matrix, line sums 3,3,3,3,2),
N_out = 21.  Type II: core = {x,y,u,v}, {x,y,u',v'}, {x}+A_i, {y}+B_j (4x4 matrix, line sums 3), N_out = 22.
U = 16 colours: the shared pair(s) first, then the cells P_i cap Q_j row by row (M_ij colours each).
Law file: header 'CELL <type> <flat matrix> <cell sizes>'; each further line 'z mass': every Z subset of U whose
occupancy vector (|Z cap cell| for the cells in order) is z gets the integer mass; all other Z get mass 0.
Checked from the definition: (1) every class of the census has exactly one law; (2) masses are positive integers and
every Z of positive mass is VALID: for some colours of x, y every core set meets T and is not inside T;
(3) p = max over all 4-subsets S of U of max(Pr[S inside Z], Pr[S misses Z]) computed exactly, and N_out*p < 1.
numpy int64 is used only for sums of non-negative integers whose total is asserted < 2^62."""
import sys, os, itertools, math
from fractions import Fraction as Fr
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'lib'))
from core32 import matrix_classes
LIM = 1 << 62


def check(path):
    lines = [l.split() for l in open(path) if l.strip()]
    h = lines[0]
    assert h[0] == 'CELL' and h[1] in ('I', 'II')
    typ, flat = h[1], h[2]
    k, npairs, nout = (5, 1, 21) if typ == 'I' else (4, 2, 22)
    rs = [3, 3, 3, 3, 2] if typ == 'I' else [3, 3, 3, 3]
    assert len(flat) == k * k
    M = [[int(flat[k * i + j]) for j in range(k)] for i in range(k)]
    assert [sum(r) for r in M] == rs == [sum(c) for c in zip(*M)]
    cells, c = [], 0
    for q in range(npairs):
        cells.append([c, c + 1]); c += 2
    rowc, colc = [[] for _ in range(k)], [[] for _ in range(k)]
    for i in range(k):
        for j in range(k):
            if M[i][j]:
                cells.append(list(range(c, c + M[i][j]))); rowc[i] += cells[-1]; colc[j] += cells[-1]; c += M[i][j]
    assert c == 16
    assert [int(s) for s in h[3:]] == [len(cl) for cl in cells]
    msk = lambda l: sum(1 << e for e in l)
    core = [(msk(cells[q]), 1, 1) for q in range(npairs)] + [(msk(r), 1, 0) for r in rowc] + [(msk(r), 0, 1) for r in colc]
    Z = np.arange(1 << 16, dtype=np.int64)
    PC = np.array([bin(i).count('1') for i in range(1 << 16)], dtype=np.int64)
    valid = np.zeros(1 << 16, bool)
    for bx in (0, 1):
        for by in (0, 1):
            ok = np.ones(1 << 16, bool)
            for m, hx, hy in core:
                red = bool((hx and bx) or (hy and by)); blue = bool((hx and not bx) or (hy and not by))
                hz = Z & m
                ok &= ((hz != 0) | red) & ~((hz == m) & (not blue))
            valid |= ok
    code = np.zeros(1 << 16, dtype=np.int64)
    for cl in cells:
        code = code * 4 + PC[Z & msk(cl)]
    law = {}
    for l in lines[1:]:
        z, w = l
        assert len(z) == len(cells) and all(0 <= int(ch) <= len(cl) for ch, cl in zip(z, cells))
        cc = 0
        for ch in z:
            cc = cc * 4 + int(ch)
        w = int(w)
        assert w > 0 and cc not in law
        law[cc] = w
    codes = np.array(sorted(law), dtype=np.int64)
    ws = np.array([law[x] for x in sorted(law)], dtype=np.int64)
    idx = np.searchsorted(codes, code); idx[idx >= len(codes)] = 0
    hit = codes[idx] == code
    mass = np.where(hit, ws[idx], 0)
    assert not ((mass > 0) & ~valid).any(), 'mass on an invalid Z'
    total = sum(int(ws[i]) * int(np.count_nonzero(hit & (idx == i))) for i in range(len(codes)))
    assert 0 < total < LIM and int(mass.sum()) == total
    sup = np.nonzero(mass)[0]; zs = Z[sup]; ms = mass[sup]
    worst = 0
    for S in itertools.combinations(range(16), 4):
        s = msk(S); h = zs & s
        worst = max(worst, int(ms[h == s].sum()), int(ms[h == 0].sum()))
    return typ, tuple(map(tuple, M)), nout, worst, total, os.path.basename(path)


def slow_check(path):
    """independent pure-Python recomputation (sets and integers only) of one law: validity and exact p."""
    lines = [l.split() for l in open(path) if l.strip()]
    typ, flat = lines[0][1], lines[0][2]
    k, npairs = (5, 1) if typ == 'I' else (4, 2)
    M = [[int(flat[k * i + j]) for j in range(k)] for i in range(k)]
    cells, c = [], 0
    for q in range(npairs):
        cells.append({c, c + 1}); c += 2
    rows, cols = [set() for _ in range(k)], [set() for _ in range(k)]
    for i in range(k):
        for j in range(k):
            if M[i][j]:
                cl = set(range(c, c + M[i][j])); c += M[i][j]; cells.append(cl); rows[i] |= cl; cols[j] |= cl
    core = [(cells[q], {'x', 'y'}) for q in range(npairs)] + [(r, {'x'}) for r in rows] + [(r, {'y'}) for r in cols]
    law = {l[0]: int(l[1]) for l in lines[1:]}
    sup = []
    for zm in range(1 << 16):
        Z = {e for e in range(16) if zm >> e & 1}
        w = law.get(''.join(str(len(Z & cl)) for cl in cells), 0)
        if w:
            assert any(all((Z | (cs & T0)) & (s | cs) and not (s | cs) <= (Z | T0) for s, cs in core)
                       for T0 in (set(), {'x'}, {'y'}, {'x', 'y'})), 'invalid'
            sup.append((zm, w))
    total = sum(w for _, w in sup)
    worst = 0
    for S in itertools.combinations(range(16), 4):
        sm = sum(1 << e for e in S)
        worst = max(worst, sum(w for zm, w in sup if zm & sm == sm), sum(w for zm, w in sup if zm & sm == 0))
    return worst, total


def main():
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    files = sorted(os.path.join(HERE, 'laws', f) for f in os.listdir(os.path.join(HERE, 'laws')))
    with Pool(nproc) as P:
        R = P.map(check, files)
    ok = True
    for typ, rs, nperm in (('I', [3, 3, 3, 3, 2], 4), ('II', [3, 3, 3, 3], 4)):
        seen, ncls, nmat = matrix_classes(rs, nperm)
        mine = [r for r in R if r[0] == typ]
        orbs = [seen[r[1]] for r in mine]
        assert len(orbs) == len(set(orbs)) == ncls, 'census mismatch type ' + typ
        nout = mine[0][2]
        worst = max(mine, key=lambda r: Fr(r[3], r[4]))
        good = all(nout * w < t for _, _, _, w, t, _ in mine)
        ok &= good
        print('type %-2s: %d matrices, %d classes, %d laws; N_out = %d; worst N_out*p = %d*%d/%d = %.6f (%s) %s' %
              (typ, nmat, ncls, len(mine), nout, nout, worst[3], worst[4], nout * worst[3] / worst[4], worst[5],
               'CERTIFIED' if good else 'NOT CERTIFIED'))
        sw, st = slow_check(os.path.join(HERE, 'laws', worst[5]))
        assert Fr(sw, st) == Fr(worst[3], worst[4]), 'slow recomputation differs'
        print('  worst law recomputed by the pure-Python routine: p = %d/%d, agrees' % (sw, st))
        for r in mine:
            if not nout * r[3] < r[4]:
                print('  FAIL', r[5], nout * r[3] / r[4])
    print('n=18, two colours of degree 6, N <= 32:', 'CERTIFIED' if ok else 'NOT CERTIFIED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
