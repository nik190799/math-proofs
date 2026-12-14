#!/usr/bin/env python3
"""check_k1k2.py -- exact certification of the two 6-triple two-star kinds left open in sided16 (palette n = 16, total 32):
   K1 = 3M3N at (Lo, Ro) = (9, 9)   and   K2 = 2M4N at (10, 8),   on u = 14 points.
Independent of the LP code: rebuilds each census with census18's census routine, checks completeness by the labelled count
sum |orbit| * placements = P(364, a) * P(364, b) and pairwise non-isomorphism, matches every class to a law in laws/<K>/,
re-derives the point groups from the class, checks every row's validity from the definitions, computes p_out and p_in
exactly (integers), and tests Lo*p_out + Ro*p_in < 1.  Cross-checks: sided16's check_law on a random sample, brute force over
all 2^14 sets Z on the worst classes.  K1 census is modulo S3 x S3 plus the swap M <-> N; that is sound because the swap
is complementation of Z, which exchanges p_in and p_out, and Lo = Ro.  Usage: python3 check_k1k2.py [K1|K2 ...]"""
import os
os.environ['OMP_NUM_THREADS'] = '1'; os.environ['OPENBLAS_NUM_THREADS'] = '1'
import sys, json, gzip, math, itertools, time, random
from fractions import Fraction as Fr
from collections import Counter
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'tables')); sys.path.insert(0, os.path.join(HERE, '..', '..', 'lib'))
import census18 as C18
import sided16 as V16
U = 14
SPEC = {'K1': (3, 3, 9, 9, True), 'K2': (2, 4, 10, 8, False)}

def group(a, b, swap):
    G = V16.perm_group([0] * a + [1] * b)
    if swap:
        assert a == b
        G = G + [[(q + a) % (2 * a) for q in p] for p in G]      # p[c] = new index of column c; swap exchanges M_j <-> N_j
    return G
def count_check(classes, a, b, G):
    k = a + b; fam = [0] * a + [1] * b; canon = set(); tot = 0
    for ty in classes:
        ty = tuple(sorted(ty)); assert all(t for t in ty) and len(ty) <= U
        for j in range(k): assert sum(1 for t in ty if (t >> j) & 1) == 3
        for j in range(k):
            for jj in range(j + 1, k):
                if fam[j] == fam[jj]: assert any(((t >> j) & 1) != ((t >> jj) & 1) for t in ty), 'repeated triple in a family'
        orb = {V16.apply(ty, p) for p in G}
        c = min(orb); assert c not in canon, 'two classes isomorphic'; canon.add(c)
        cnt = Counter(ty)
        tot += len(orb) * math.factorial(U) // (math.prod(math.factorial(v) for v in cnt.values()) * math.factorial(U - len(ty)))
    want = math.perm(math.comb(U, 3), a) * math.perm(math.comb(U, 3), b)
    assert tot == want, ('census incomplete', tot, want)

CBI = np.array([[math.comb(n, k) for k in range(5)] for n in range(U + 1)], dtype=np.int64)
def check(args):
    """exact, vectorised: returns (p_out, p_in, value) for class ty with law."""
    ty, a, b, law, Lo, Ro = args
    cnt = Counter(ty); free = U - len(ty)
    masks = sorted(cnt); sizes = [cnt[m] for m in masks]
    if free: masks = [0] + masks; sizes = [free] + sizes
    assert sorted(zip(law['masks'], law['sizes'])) == sorted(zip(masks, sizes)), 'law groups do not match the class'
    lm, ls = law['masks'], law['sizes']; G = np.array(ls, dtype=np.int64)
    rows = law['rows']
    for s, w in rows:
        assert type(w) is int and w > 0 and len(s) == len(ls) and all(type(x) is int for x in s)
    S = np.array([s for s, w in rows], dtype=np.int64); W = np.array([w for s, w in rows], dtype=np.int64)
    assert len({tuple(s) for s, w in rows}) == len(rows) and (S >= 0).all() and (S <= G).all()
    D = int(W.sum()); assert D < 2 ** 40
    for j in range(a + b):
        idx = [i for i, m in enumerate(lm) if (m >> j) & 1]; assert int(G[idx].sum()) == 3
        if j < a: assert (S[:, idx] > 0).any(1).all(), 'row misses a meet triple'
        else: assert (S[:, idx] < G[idx]).any(1).all(), 'row contains a not-inside triple'
    T = np.array(V16.profiles(ls), dtype=np.int64)     # all occupancy profiles of a 4-set S of points
    bi = (0, 1); bo = (0, 1)
    for q0 in range(0, len(T), 256):
        Tq = T[q0:q0 + 256]
        Ai = np.ones((len(Tq), len(S)), dtype=np.int64); Ao = Ai.copy(); den = np.ones(len(Tq), dtype=np.int64)
        for i, g in enumerate(ls):
            Ai *= CBI[S[None, :, i], Tq[:, i, None]]; Ao *= CBI[g - S[None, :, i], Tq[:, i, None]]; den *= CBI[g, Tq[:, i]]
        assert (Ai <= 1001).all() and (Ao <= 1001).all()
        ni = Ai @ W; no = Ao @ W                          # < 1001 * 2^40 < 2^63
        for x, y, d in zip(ni.tolist(), no.tolist(), den.tolist()):
            if x * bi[1] > bi[0] * d: bi = (x, d)
            if y * bo[1] > bo[0] * d: bo = (y, d)
    pin = Fr(bi[0], bi[1] * D); pout = Fr(bo[0], bo[1] * D)
    return pout, pin, Lo * pout + Ro * pin

def run(K, P):
    a, b, Lo, Ro, swap = SPEC[K]; t = time.time()
    G = group(a, b, swap); C18.M = U
    cl = C18.census([0] * a + [1] * b, G)
    count_check(cl, a, b, G)
    print(f'{K} = {a}M{b}N@({Lo},{Ro}): census rebuilt, {len(cl)} classes, completeness count and non-isomorphism checked ({time.time()-t:.0f}s)', flush=True)
    lawmap = {}
    d = os.path.join(HERE, 'laws', K)
    for fn in sorted(os.listdir(d)):
        if not fn.endswith('.json.gz'): continue
        for r in json.load(gzip.open(os.path.join(d, fn), 'rt')):
            assert r['ok'], ('law file holds a failed class', fn)
            key = tuple(sorted(r['types'])); assert key not in lawmap; lawmap[key] = r
    keys = [tuple(sorted(ty)) for ty in cl]
    missing = [k for k in keys if k not in lawmap]
    assert not missing, (f'{len(missing)} classes have no law')
    assert len(lawmap) == len(keys)
    res = P.map(check, [(ty, a, b, lawmap[k], Lo, Ro) for ty, k in zip(cl, keys)], chunksize=16)
    vals = [r[2] for r in res]; fails = sum(v >= 1 for v in vals)
    iw = max(range(len(cl)), key=lambda i: vals[i])
    # cross-check 1: sided16's (non-vectorised) exact check_law on a random sample + the worst 5
    order = sorted(range(len(cl)), key=lambda i: -vals[i])
    smp = sorted(set(random.Random(629).sample(range(len(cl)), 200)) | set(order[:5]))
    r2 = P.map(V16.check_law, [(tuple(cl[i]), 'M' * a + 'N' * b, U, lawmap[keys[i]], Lo, Ro) for i in smp])
    for i, x in zip(smp, r2): assert x == res[i], 'two exact evaluators disagree'
    # cross-check 2: brute force over all 2^14 sets Z on the worst 3 classes
    for i in order[:3]:
        bo, bi = V16.brute(cl[i], 'M' * a + 'N' * b, U, lawmap[keys[i]])
        assert (bo, bi) == (res[i][0], res[i][1]), 'brute force disagrees'
    print(f'{K}: {len(cl)} classes checked, failures {fails}, worst exact value {float(vals[iw]):.6f} = {vals[iw]} '
          f'(class {list(cl[iw])}); cross-checks passed ({time.time()-t:.0f}s)', flush=True)
    return fails, vals[iw]
if __name__ == '__main__':
    t0 = time.time(); Ks = sys.argv[1:] or ['K1', 'K2']; ok = True
    with Pool(4) as P:
        for K in Ks:
            f, w = run(K, P); ok &= (f == 0 and w < 1)
    print(('ALL CHECKS PASSED' if ok else 'FAILURES PRESENT') + f'  ({time.time()-t0:.0f} s)')
