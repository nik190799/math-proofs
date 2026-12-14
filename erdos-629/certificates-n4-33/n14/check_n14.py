#!/usr/bin/env python3
"""check_n14.py -- palette n = 14, total N = 32 (proof.md, Section 7).  |U| = 13, x a colour of least degree d, 5 <= d <= 9.
  * x-blue group laws (laws_q14.json): census of k <= 4 distinct triples in a 13-set regenerated, one law per class, P_a.
  * x-bit group laws (Lemma 4.2) for (d, a) = (5, 2), (6, 2), (6, 3): census of d tails covering 13 points modulo
    S_a x S_(d-a) counted by Burnside's lemma (14, 839, 1047 classes); laws in pairwise different classes, as many as
    classes; each law checked from the definition (core32.check_group_law, bit=True).
  * cell (8, 4): exactly one class of 4 distinct triples has 24 p >= 1, and it is the class K4 (6 points, each in exactly
    two triples); the hand argument of proof.md then shows that the cell is empty.
All tests N_out * p < 1 are exact (Fractions)."""
import os, sys, json
from fractions import Fraction as Fr
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'lib'))
import core32 as V

U = 13


def job(arg):
    law, bit, d, a = arg
    assert law['q'] == U + 1
    if bit:
        assert (law['d'], law['a']) == (d, a)
        return V.check_group_law(law, U, d, a, True)
    k = law['k']
    return (k,) + V.check_group_law(law, U, k, k, False)


def main():
    nob = json.load(open(os.path.join(HERE, 'laws_q14.json')))
    bitfiles = {(5, 2): 'bit_d5_a2.json', (6, 2): 'bit_d6_a2.json', (6, 3): 'bit_d6_a3.json'}
    bl = {key: json.load(open(os.path.join(HERE, f))) for key, f in bitfiles.items()}
    with Pool(4) as P:
        r0 = P.map(job, [(L, False, None, None) for L in nob])
        rb = {key: P.map(job, [(L, True) + key for L in bl[key]], chunksize=8) for key in bl}
        burn = {key: P.apply_async(V.burnside_star_classes, (key[0], key[1], U)) for key in bl}
        burn = {key: r.get() for key, r in burn.items()}
    by = {k: {} for k in range(5)}
    for k, cn, p in r0:
        assert cn not in by[k]
        by[k][cn] = p
    for k in range(5):
        assert set(by[k]) == set(V.nobit_classes(k, U)), 'census mismatch k=%d' % k
    assert [len(by[k]) for k in range(5)] == [1, 1, 3, 12, 66]
    P_ = {k: max(by[k].values()) for k in range(5)}
    print('x-blue laws: census 1/1/3/12/66 classes on 13 points, one law each')
    for k in range(5):
        print('  P_%d = %s = %.6f' % (k, P_[k], float(P_[k])))
    PB = {}
    for key, res in rb.items():
        cls = {}
        for cn, p in res:
            assert len(cn) == U and cn not in cls, 'two laws for one class'
            cls[cn] = p
        nclass, nlab = burn[key]
        assert len(cls) == nclass, ('census mismatch', key, len(cls), nclass)
        PB[key] = max(cls.values())
        print('x-bit laws (d,a)=%s: %d type multisets, %d classes (Burnside), %d laws; worst p = %s' % (key, nlab, nclass, len(cls), PB[key]))
    assert 3 * 4 < U and 14 * 10 > 128          # 5 <= d <= 9
    ok = True; worst = (0, None)

    def cell(name, nout, p):
        nonlocal ok, worst
        v = nout * p
        ok &= v < 1
        if v > worst[0]: worst = (v, name)
        print('  cell %-32s N_out=%d  N_out*p = %s = %.6f %s' % (name, nout, v, float(v), 'OK' if v < 1 else 'FAIL'))
    for d in range(5, 10):
        for a in range(0, d // 2 + 1):
            if (d, a) in PB:
                cell('(%d,%d) x-bit' % (d, a), 32 - d, PB[(d, a)])
            elif (d, a) == (8, 4):
                bad = [cn for cn, p in by[4].items() if 24 * p >= 1]
                assert len(bad) == 1, bad
                K4 = bad[0]
                assert len(K4) == 6 and all(bin(m).count('1') == 2 for m in K4)
                good = max(p for cn, p in by[4].items() if cn != K4)
                print('  cell (8,4): the only class with 24p >= 1 is K4 = %s (6 points, each in two tails), 24p = %.6f;'
                      ' all other 65 classes: 24p <= %.6f' % (K4, float(24 * by[4][K4]), float(24 * good)))
                cell('(8,4) left tails not K4', 24, good)
                print('  cell (8,4) with K4 on both sides: the 8 tails cover at most 6 + 6 = 12 < 13 points: impossible')
                assert 6 + 6 < U
            else:
                cell('(%d,%d) x blue' % (d, a), 32 - d, P_[a])
    print('PALETTE n=14: %s  worst %.6f = %s at %s  [83 + 14 + 839 + 1047 laws]' % ('CERTIFIED' if ok else 'FAILED', float(worst[0]), worst[0], worst[1]))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
