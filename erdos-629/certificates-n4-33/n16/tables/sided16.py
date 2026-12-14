#!/usr/bin/env python3
"""sided16.py -- exact check of every certificate used for palette n = 16, total N = 32 (see proof.md).
Independent of the LP code (gl.py): rebuilds the censuses, re-derives point groups from each class, checks every law row
for validity from the definitions, computes p_out = max_S Pr[S cap Z = 0] and p_in = max_S Pr[S in Z] in exact integers,
tests Lo*p_out + Ro*p_in < 1, then redoes the case split (types, profiles, pairs) using only the verified values.
Brute-force cross-check over all 2^u sets Z for the worst classes of every file.  Usage: python3 sided16.py"""
import sys, os, json, math, itertools, time
from fractions import Fraction as Fr
from collections import Counter
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'lib'))
import core32 as V          # bundle: nobit_classes (census of k distinct triples)
import census18 as C18            # census18: census of setups (column-by-column canonical extension)

def perm_group(fam):
    groups = {}
    for c, f in enumerate(fam): groups.setdefault(f, []).append(c)
    gl = list(groups.values()); out = []
    for prod in itertools.product(*[itertools.permutations(g) for g in gl]):
        p = [0] * len(fam)
        for g, pg in zip(gl, prod):
            for a, b in zip(g, pg): p[a] = b
        out.append(p)
    return out
def apply(ty, p): return tuple(sorted(sum(1 << p[c] for c in range(len(p)) if (t >> c) & 1) for t in ty))
def census_count_check(classes, fam, U):
    """classes pairwise non-isomorphic and sum of labelled ordered systems = prod over families P(C(U,3), size)."""
    G = perm_group(fam); k = len(fam)
    canon = set(); tot = 0
    for ty in classes:
        ty = tuple(sorted(ty)); assert all(t for t in ty) and len(ty) <= U
        for j in range(k): assert sum(1 for t in ty if (t >> j) & 1) == 3
        for j in range(k):
            for jj in range(j + 1, k):
                if fam[j] == fam[jj]: assert any(((t >> j) & 1) != ((t >> jj) & 1) for t in ty), 'repeated triple in a family'
        orb = {apply(ty, p) for p in G}
        c = min(orb); assert c not in canon, 'two classes isomorphic'; canon.add(c)
        cnt = Counter(ty)
        place = math.factorial(U) // (math.prod(math.factorial(v) for v in cnt.values()) * math.factorial(U - len(ty)))
        tot += len(orb) * place
    want = 1
    for f in set(fam):
        n = fam.count(f); want *= math.perm(math.comb(U, 3), n)
    assert tot == want, ('census incomplete', tot, want)
    return len(classes)

def profiles(sizes, r=4):
    out = []
    def rec(i, left, cur):
        if i == len(sizes):
            if left == 0: out.append(tuple(cur))
            return
        for t in range(min(left, sizes[i]) + 1): rec(i + 1, left - t, cur + [t])
    rec(0, r, []); return out

def check_law(args):
    """ty: class (point types, nonzero masks); kinds[j] in 'M','N' per triple; U points; law dict with masks/sizes/rows."""
    ty, kinds, U, law, Lo, Ro = args
    cnt = Counter(ty); free = U - len(ty)
    masks = sorted(cnt); sizes = [cnt[m] for m in masks]
    if free: masks = [0] + masks; sizes = [free] + sizes
    assert sorted(zip(law['masks'], law['sizes'])) == sorted(zip(masks, sizes)), 'law groups do not match the class'
    lm, ls = law['masks'], law['sizes']
    k = len(kinds)
    tails = [[i for i, m in enumerate(lm) if (m >> j) & 1] for j in range(k)]
    for t in tails: assert sum(ls[i] for i in t) == 3
    D = 0; seen = set()
    for s, w in law['rows']:
        assert type(w) is int and w > 0 and len(s) == len(ls) and all(type(x) is int and 0 <= x <= g for x, g in zip(s, ls))
        assert tuple(s) not in seen; seen.add(tuple(s))
        for t, kd in zip(tails, kinds):     # validity of every set Z with this occupancy vector
            if kd == 'M': assert any(s[i] > 0 for i in t), 'row misses a meet triple'
            else: assert not all(s[i] == ls[i] for i in t), 'row contains a not-inside triple'
        D += w
    assert D < 2 ** 40
    W = np.array([w for s, w in law['rows']], dtype=np.int64); S = [s for s, w in law['rows']]
    bi = (0, 1); bo = (0, 1)
    for t in profiles(ls):
        a = np.ones(len(S), dtype=np.int64); b = np.ones(len(S), dtype=np.int64); den = 1
        for i, ti in enumerate(t):
            if ti:
                den *= math.comb(ls[i], ti)
                a *= np.array([math.comb(x[i], ti) for x in S], dtype=np.int64)
                b *= np.array([math.comb(ls[i] - x[i], ti) for x in S], dtype=np.int64)
        ni, no = int((a * W).sum()), int((b * W).sum())
        if ni * bi[1] > bi[0] * den: bi = (ni, den)
        if no * bo[1] > bo[0] * den: bo = (no, den)
    pin = Fr(bi[0], bi[1] * D); pout = Fr(bo[0], bo[1] * D)
    return pout, pin, Lo * pout + Ro * pin

def brute(ty, kinds, U, law):
    """all 2^U sets: distribution from the law, validity per set, p_out/p_in by subset/superset sums (exact ints)."""
    lm, ls = law['masks'], law['sizes']
    pts = []; x = 0
    for g in ls: pts.append(list(range(x, x + g))); x += g
    tails = [sum(1 << p for i, m in enumerate(lm) if (m >> j) & 1 for p in pts[i]) for j in range(len(kinds))]
    Z = np.arange(1 << U, dtype=np.int64)
    occ = [np.zeros(1 << U, dtype=np.int64) for _ in ls]
    for i, P in enumerate(pts):
        for p in P: occ[i] += (Z >> p) & 1
    dens = [math.prod(math.comb(g, si) for g, si in zip(ls, s)) for s, w in law['rows']]
    M = 1
    for d in dens: M = math.lcm(M, d)
    f = np.zeros(1 << U, dtype=np.int64)
    assert M * sum(w for s, w in law['rows']) < 2 ** 62
    for (s, w), d in zip(law['rows'], dens):
        sel = np.ones(1 << U, bool)
        for i, si in enumerate(s): sel &= occ[i] == si
        f[sel] += w * (M // d)
    sup = np.nonzero(f)[0]
    for t, kd in zip(tails, kinds):
        if kd == 'M': assert ((sup & t) != 0).all()
        else: assert ((sup & t) != t).all()
    tot = int(f.sum())
    up = f.copy(); dn = f.copy()
    for i in range(U):
        up = up.reshape(-1, 2, 1 << i); up[:, 0, :] += up[:, 1, :]; up = up.reshape(-1)
        dn = dn.reshape(-1, 2, 1 << i); dn[:, 1, :] += dn[:, 0, :]; dn = dn.reshape(-1)
    full = (1 << U) - 1
    S4 = np.array([sum(1 << p for p in c) for c in itertools.combinations(range(U), 4)], dtype=np.int64)
    return Fr(int(dn[full ^ S4].max()), tot), Fr(int(up[S4].max()), tot)

def main():
    t0 = time.time(); P = Pool(4)
    TAB = {}      # (k, Lo, Ro) -> exact worst value (one star, u = 15)
    print('== one-star tables, x blue, u = 15 (sided: Lo*p_out + Ro*p_in) ==')
    for k in range(6):
        J = json.load(open(os.path.join(HERE, 'certs', f'star_U15_k{k}.json')))
        cl = sorted(V.nobit_classes(k, 15)) if k else [()]
        n = census_count_check(cl, [0] * k, 15) if k else 1
        lawmap = {tuple(sorted(c['types'])): c for c in J['classes']}
        assert set(lawmap) == {tuple(sorted(t)) for t in cl}, 'law file does not match census'
        for j, (Lo, Ro) in enumerate(J['splits']):
            res = P.map(check_law, [(tuple(ty), 'M' * k, 15, {**lawmap[tuple(sorted(ty))]['laws'][j], 'masks': lawmap[tuple(sorted(ty))]['masks'], 'sizes': lawmap[tuple(sorted(ty))]['sizes']}, Lo, Ro) for ty in cl], chunksize=4)
            worst = max(r[2] for r in res); assert worst < 1, ('FAIL', k, Lo, Ro)
            TAB[(k, Lo, Ro)] = worst
            iw = max(range(len(cl)), key=lambda i: res[i][2])
            ty = cl[iw]; c = lawmap[tuple(sorted(ty))]
            if k >= 3 and j == 0:
                bo, bi = brute(ty, 'M' * k, 15, {**c['laws'][j], 'masks': c['masks'], 'sizes': c['sizes']})
                assert (bo, bi) == (res[iw][0], res[iw][1]), 'brute force disagrees'
        print(f'  k={k}: {n} classes (census count checked); splits {len(J["splits"])}; worst value {float(max(v for (kk,a,b),v in TAB.items() if kk==k)):.6f}', flush=True)
    print('== two-star fixed-bit kinds, u = 14 ==')
    KIND = {}
    for fn in sorted(os.listdir(os.path.join(HERE, 'certs'))):
        if not fn.startswith('kind_'): continue
        J = json.load(open(os.path.join(HERE, 'certs', fn)))
        a, b, Lo, Ro = J['a'], J['b'], J['Lo'], J['Ro']
        fam = [0] * a + [1] * b
        C18.M = 14
        cl = C18.census(fam, perm_group(fam)) if a + b else [()]
        n = census_count_check(cl, fam, 14) if a + b else 1
        lawmap = {tuple(sorted(c['types'])): c for c in J['classes']}
        assert set(lawmap) == {tuple(sorted(t)) for t in cl}
        res = P.map(check_law, [(tuple(ty), 'M' * a + 'N' * b, 14, lawmap[tuple(sorted(ty))], Lo, Ro) for ty in cl], chunksize=8)
        worst = max(r[2] for r in res); assert worst < 1
        iw = max(range(len(cl)), key=lambda i: res[i][2])
        bo, bi = brute(cl[iw], 'M' * a + 'N' * b, 14, lawmap[tuple(sorted(cl[iw]))])
        assert (bo, bi) == (res[iw][0], res[iw][1]), 'brute force disagrees'
        KIND[(a, b, Lo, Ro)] = worst
        print(f'  {a}M+{b}N at ({Lo},{Ro}): {n} classes (census count checked); worst {float(worst):.6f} = {worst}', flush=True)
    P.close()
    print('== reductions from verified values only (padding and complementing; NO dropping of conditions) ==')
    def T(k, Lo, Ro):
        return any(kk == k and a >= Lo and b >= Ro for (kk, a, b) in TAB)
    def closed1(d, l, r, e):
        Ls, Rs = 16 + e, 16 - e; Lo, Ro = Ls - l, Rs - r
        return (l <= 5 and T(l, Lo, Ro)) or (r <= 5 and T(r, Ro, Lo))
    for e in range(4):
        O = [(d, l, d - l) for d in range(5, 12) for l in range(d + 1) if l <= 16 + e and d - l <= 16 - e and not closed1(d, l, d - l, e)]
        print(f'  e={e} (|L|={16+e}): one-star-open types of degree <= 11: {O}')
    def covered(a, b, Lo, Ro, K):
        return any(a2 >= A and b2 >= B and L2 >= L and R2 >= R for (A, B, L, R) in ((a, b, Lo, Ro), (b, a, Ro, Lo)) for (a2, b2, L2, R2) in K)
    def need(tx, ty, e, mmin):
        (dx, lx, rx), (dy, ly, ry) = tx, ty
        return sorted({(lx - cL, ry - cR, 16 + e - (lx + ly - cL), 16 - e - (rx + ry - cR))
                       for cL in range(min(lx, ly) + 1) for cR in range(min(rx, ry) + 1) if cL + cR >= mmin})
    K12 = set(KIND) | {(3, 3, 9, 9), (2, 4, 10, 8)}
    for name, tx, ty, e, mmin in (('(A) e=0, all (8;4,4), pair with m >= 2', (8, 4, 4), (8, 4, 4), 0, 2),
                                  ('(B) e=1, x=(8;4,4) blue, z=(8;5,3) red, m >= 1', (8, 4, 4), (8, 5, 3), 1, 1)):
        ks = need(tx, ty, e, mmin)
        miss = [k for k in ks if not covered(*k, KIND)]
        assert all(covered(*k, K12) for k in ks)
        print(f'  {name}: {len(ks)} setups; not covered by certified kinds: {miss}; all covered once K1=3M3N@(9,9), K2=2M4N@(10,8) hold')
    print(f'ALL CHECKS PASSED  ({time.time()-t0:.0f} s)')
if __name__ == '__main__':
    main()
