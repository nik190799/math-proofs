#!/usr/bin/env python3
"""check_n13.py -- palette n = 13, total N = 32 (proof.md, Section 6).
One star at a colour x of least degree d (4 <= d <= 9), x blue, a <= floor(d/2) distinct left tails, |U| = 12.
Checks: the census of k <= 4 distinct triples in a 12-set (1, 1, 3, 12, 66 classes) is regenerated; every class has exactly
one law in laws_q13.json; every law is checked from the definition (core32.check_group_law); P_a = max p over the classes
with a tails; (32 - d) * P_a < 1 for every cell, in exact arithmetic."""
import os, sys, json
from fractions import Fraction as Fr
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'lib'))
import core32 as V

U = 12


def job(law):
    k = law['k']
    assert law['q'] == U + 1
    cn, p = V.check_group_law(law, U, k, k, False)
    return k, cn, p


def main():
    laws = json.load(open(os.path.join(HERE, 'laws_q13.json')))
    with Pool(4) as P:
        res = P.map(job, laws)
    by = {k: {} for k in range(5)}
    for k, cn, p in res:
        assert cn not in by[k], 'two laws for one class'
        by[k][cn] = p
    for k in range(5):
        cl = V.nobit_classes(k, U)
        assert set(by[k]) == set(cl), 'census mismatch k=%d' % k
    print('census of k distinct triples in a 12-set, k=0..4: %s classes; one law each' % '/'.join(str(len(by[k])) for k in range(5)))
    assert [len(by[k]) for k in range(5)] == [1, 1, 3, 12, 66]
    P_ = {k: max(by[k].values()) for k in range(5)}
    for k in range(5):
        print('  P_%d = %s = %.6f' % (k, P_[k], float(P_[k])))
    assert 3 * 3 < U and 13 * 10 > 128          # least degree d satisfies 4 <= d <= 9
    ok = True; worst = (0, None)
    for d in range(4, 10):
        for a in range(0, d // 2 + 1):
            v = (32 - d) * P_[a]
            ok &= v < 1
            if v > worst[0]: worst = (v, (d, a))
            print('  cell (d,a)=(%d,%d): (32-d)*P_a = %s = %.6f %s' % (d, a, v, float(v), 'OK' if v < 1 else 'FAIL'))
    print('PALETTE n=13: %s  worst %.6f = %s at (d,a)=%s  [83 laws]' % ('CERTIFIED' if ok else 'FAILED', float(worst[0]), worst[0], worst[1]))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
