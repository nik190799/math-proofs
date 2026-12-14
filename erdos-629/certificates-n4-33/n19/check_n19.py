#!/usr/bin/env python3
"""check_n19.py -- palette n = 19, total N = 32 (proof.md, Section 12).  Two colours x, y of degree 6 sharing exactly one
list; core = the 11 lists through x or y; N_out = 21; U = 17 colours.  Census: 5x5 matrices with all line sums 3 modulo
row and column permutations and transposition (153040 matrices, 30 classes), regenerated.  Each class law (laws/) is
checked on all 2^17 sets Z (validity from the definition, exact p) by core32.check_twostar; test 21 p < 1."""
import os, sys
from fractions import Fraction as Fr
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'lib'))
import core32 as V
NOUT = 21


def job(f):
    tag, M, npairs, mode, ent = V.parse_twostar(os.path.join(HERE, 'laws', f), '19')
    w, t = V.check_twostar(M, npairs, mode, ent)
    return tuple(tuple(r) for r in M), w, t, f


def main():
    fs = sorted(os.listdir(os.path.join(HERE, 'laws')))
    with Pool(4) as P:
        mres = P.apply_async(V.matrix_classes, ((3, 3, 3, 3, 3), 5))
        res = P.map(job, fs)
        seen, ncl, nmat = mres.get()
    print('5x5 matrices with line sums 3: %d matrices, %d classes' % (nmat, ncl))
    ids = [seen[M] for M, w, t, f in res]
    assert len(res) == ncl == len(set(ids)) == 30, 'census mismatch'
    ok = all(NOUT * w < t for M, w, t, f in res)
    M, w, t, f = max(res, key=lambda r: Fr(r[1], r[2]))
    print('%d class laws; worst p = %s, %d p = %.6f (%s)' % (len(res), Fr(w, t), NOUT, NOUT * w / t, f))
    print('PALETTE n=19: %s  worst %d*p = %.6f' % ('CERTIFIED' if ok else 'FAILED', NOUT, NOUT * w / t))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
