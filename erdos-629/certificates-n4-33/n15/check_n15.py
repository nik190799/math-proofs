#!/usr/bin/env python3
"""check_n15.py -- palette n = 15, total N = 32 (proof.md, Section 8).  |U| = 14.
A colour c of degree d with a = min(#left, #right) lists is KILLED if one of the following certificates applies
(after side exchange its a lists are on the left):
  * x-blue group laws, k = a distinct left tails: (32 - d) * P_a < 1, P_a = max p over the classes of a triples
    (k <= 4: laws1_q15.json; k = 5: blue_k5.json; k = 6: blue_k6.json);
  * x-bit group laws (Lemma 4.2) for (d, a) = (5,1), (5,2), (6,2), (6,3): (32 - d) * p < 1 for every class;
  * the structure-free law (generic_laws.json): exact E(d, a) < 1;
  * extension laws: base = k = 6 (a <= 9) or k = 5 (a = 10) of the left tails; for every class of the base census some
    law in the pool has E = (32-d) p + (a-k) m3 + (d-a) c3 < 1.
The script shows: every colour of degree 5, 6, 9, 10, 11 and every colour of degree >= 12 (any a <= d/2, d <= 30) is killed.
Censuses: k <= 5 distinct triples by direct enumeration (core32.nobit_classes); k = 6 by augmenting every 5-class by a
sixth distinct triple in all ways (complete, since deleting a triple of a 6-system leaves a 5-system); star censuses by
Burnside's lemma (core32.burnside_star_classes).  All values are exact."""
import os, sys, json
os.environ['OMP_NUM_THREADS'] = '1'
from fractions import Fraction as F
from collections import Counter
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'lib'))
import core32 as V
import extverify as X
from math import comb

U = 14


def augment(prev, k):
    """canonical type tuples of all systems of k distinct triples obtained from the (k-1)-systems prev by one new triple."""
    res = set()
    for ty in prev:
        cnt = Counter(ty); groups = sorted(cnt); sizes = [cnt[m] for m in groups]
        groups.append(0); sizes.append(U - len(ty))
        G = len(groups)

        def rec(i, left, cur):
            if i == G:
                if left == 0:
                    yield tuple(cur)
                return
            for c in range(min(left, sizes[i]) + 1):
                yield from rec(i + 1, left - c, cur + [c])
        for ch in rec(0, 3, []):
            new = []
            for m, g, c in zip(groups, sizes, ch):
                new += [m | (1 << (k - 1))] * c + [m] * (g - c)
            new = [m for m in new if m]
            if all(sum(1 for m in new if (m >> j) & 1 and (m >> (k - 1)) & 1) < 3 for j in range(k - 1)):
                res.add(V.canon_types(new, k, k))
    return res


def job_group(arg):
    law, bit, d, a = arg
    assert law['q'] == U + 1
    if bit:
        assert (law['d'], law['a']) == (d, a)
        return V.check_group_law(law, U, d, a, True)
    k = law['k']
    return (k,) + V.check_group_law(law, U, k, k, False)


def job_ext(arg):
    fn, k, L = arg
    return (fn, k) + X.check(L, k)


# structure-free law: c red iff b = 1, Z a uniform j-subset of U with probability lam[b][j]
SUB = [F(comb(10, j - 4), comb(14, j)) if j >= 4 else F(0) for j in range(15)]
DIS = [F(comb(10, j), comb(14, j)) for j in range(15)]
Q3M = [F(comb(11, j), comb(14, j)) for j in range(15)]
Q3C = [F(comb(11, j - 3), comb(14, j)) if j >= 3 else F(0) for j in range(15)]


def generic_E(d, a, lam):
    l0, l1 = lam[:15], lam[15:]
    assert all(x >= 0 for x in lam) and sum(lam) == 1
    ps = sum((x + y) * s for x, y, s in zip(l0, l1, SUB)); pd = sum((x + y) * s for x, y, s in zip(l0, l1, DIS))
    return (32 - d) * max(ps, pd) + a * sum(x * q for x, q in zip(l0, Q3M)) + (d - a) * sum(y * q for y, q in zip(l1, Q3C))


def main():
    J = lambda f: json.load(open(os.path.join(HERE, f)))
    nob = J('laws1_q15.json')
    bitfiles = {(5, 1): 'bit_d5_a1.json', (5, 2): 'bitlaws_q15_d5_a2.json', (6, 2): 'bit_d6_a2.json', (6, 3): 'bitlaws_q15_d6_a3.json'}
    pool = [('blue_k5.json', 5, L) for L in J('blue_k5.json')] + [('blue_k6.json', 6, L) for L in J('blue_k6.json')]
    for fn, k in (('ext_14_7.json', 6), ('ext_16_8.json', 6), ('ext_18_9.json', 6), ('ext5_20_10.json', 5)):
        pool += [(fn, k, L) for L in J(fn)]
    with Pool(4) as P:
        aburn = {key: P.apply_async(V.burnside_star_classes, (key[0], key[1], U)) for key in bitfiles}
        r0 = P.map(job_group, [(L, False, None, None) for L in nob])
        rb = {key: P.map(job_group, [(L, True) + key for L in J(f)], chunksize=4) for key, f in bitfiles.items()}
        rx = P.map(job_ext, pool, chunksize=8)
        burn = {key: r.get() for key, r in aburn.items()}
    # ---- censuses of distinct triples
    C = {k: set(V.nobit_classes(k, U)) for k in range(6)}
    C[6] = augment(C[5], 6)
    print('census of k distinct triples in a 14-set: ' + ', '.join('k=%d: %d' % (k, len(C[k])) for k in range(7)) +
          '  (k <= 5 by enumeration, k = 6 by augmentation of the 5-classes)')
    assert [len(C[k]) for k in range(7)] == [1, 1, 3, 12, 66, 444, 4262]
    # ---- P_a
    by = {k: {} for k in range(7)}
    for k, cn, p in r0:
        assert cn not in by[k]; by[k][cn] = p
    for fn, k, cn, p, m3, c3 in rx:
        if fn.startswith('blue_'):
            assert cn not in by[k]; by[k][cn] = p
    for k in range(7):
        assert set(by[k]) == C[k], 'x-blue census mismatch k=%d' % k
    Pa = {k: max(by[k].values()) for k in range(7)}
    for k in range(7):
        print('  P_%d = %s = %.7f  (%d laws)' % (k, Pa[k], float(Pa[k]), len(by[k])))
    # ---- x-bit laws
    PB = {}
    for key, res in rb.items():
        cls = {}
        for cn, p in res:
            assert len(cn) == U and cn not in cls; cls[cn] = p
        assert len(cls) == burn[key][0], ('census mismatch', key)
        PB[key] = max(cls.values())
        print('x-bit laws (d,a)=%s: %d classes (Burnside), %d laws, worst p = %s' % (key, burn[key][0], len(cls), PB[key]))
    ok = True; worst = [(0, None)]

    def note(v, name):
        nonlocal ok
        ok &= v < 1
        if v > worst[0][0]: worst[0] = (v, name)
        print('  cell %-28s value %s = %.6f %s' % (name, v if len(str(v)) < 40 else '(exact)', float(v), 'OK' if v < 1 else 'FAIL'))
    print('== low degrees ==')
    assert 3 * 4 < U                                          # every degree is >= 5
    for d in (5, 6, 7, 8, 9, 10, 11):
        for a in range(0, d // 2 + 1):
            if (d, a) in PB:
                note((32 - d) * PB[(d, a)], '(%d,%d) x-bit' % (d, a))
            elif (d, a) in ((7, 3), (8, 4)):
                print('  cell (%d,%d) not killed (allowed in a surviving jam)' % (d, a))
            else:
                note((32 - d) * Pa[a], '(%d,%d) x blue' % (d, a))
    print('== degrees >= 12 (d <= 30, since every other colour has degree >= 7 once degrees 5, 6 are killed) ==')
    assert 128 - 14 * 7 == 30
    gen = J('generic_laws.json')
    ext_res = [(fn, k, cn, p, m3, c3) for fn, k, cn, p, m3, c3 in rx]
    GENOK = {}
    for d in range(12, 31):
        for a in range(0, d // 2 + 1):
            if a <= 6:
                v = (32 - d) * Pa[a]
                if v >= 1 or d == 12: note(v, '(%d,%d) x blue' % (d, a))
                ok &= v < 1
                continue
            lam = [F(x, y) for x, y in gen['%d,%d' % (d, a)]['lam']]
            E = generic_E(d, a, lam)
            assert [E.numerator, E.denominator] == gen['%d,%d' % (d, a)]['E']
            if E < 1:
                GENOK[(d, a)] = E
                continue
            k = 5 if a == 10 else 6
            best = {}
            for fn, kk, cn, p, m3, c3 in ext_res:
                if kk != k: continue
                e = X.E(d, a, k, p, m3, c3)
                if e < 1 and (cn not in best or e < best[cn]): best[cn] = e
            assert set(best) <= C[k]
            miss = len(C[k] - set(best))
            w = max(best.values())
            ok &= miss == 0
            note(w, '(%d,%d) extension, base k=%d' % (d, a, k))
            if miss: print('    MISSING %d base classes' % miss)
    print('  all (d, a) with a <= 6, 12 <= d <= 30: (32-d) P_a < 1 (worst (12,6): 20 P_6 = %.6f)' % float(20 * Pa[6]))
    print('  structure-free law closes %d cells with a >= 7 (worst E = %.6f); the other cells use extension laws'
          % (len(GENOK), float(max(GENOK.values()))))
    open_ext = sorted((d, a) for d in range(14, 31) for a in range(7, d // 2 + 1) if (d, a) not in GENOK)
    print('  cells closed by extension laws: %s' % open_ext)
    print('PALETTE n=15: %s  worst %.6f at %s  (surviving colours have degree 7 (a=3) or 8 (a=4); 15*8 = 120 < 128)'
          % ('CERTIFIED' if ok else 'FAILED', float(worst[0][0]), worst[0][1]))
    assert 15 * 8 < 128
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
