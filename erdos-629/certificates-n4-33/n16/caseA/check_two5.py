#!/usr/bin/env python3
"""check_two5.py -- palette n = 16, total N = 32: at most one colour has degree 5 (proof.md, Section 9.1).
Two colours x, y of degree 5 share exactly one list; core = the 9 lists through x or y; N_out = 23; U = 14 colours.
Census: 4x4 matrices with line sums 3 modulo row/column permutations and transposition (2008 matrices, 12 classes),
regenerated.  Each class law (tslaws/) is checked on all 2^14 sets Z by core32.check_twostar; test 23 p < 1."""
import os, sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'lib'))
import core32 as V
NOUT = 23


def main():
    seen, ncl, nmat = V.matrix_classes((3, 3, 3, 3), 4)
    print('4x4 matrices with line sums 3: %d matrices, %d classes' % (nmat, ncl))
    res = []
    for f in sorted(os.listdir(os.path.join(HERE, 'tslaws'))):
        tag, M, npairs, mode, ent = V.parse_twostar(os.path.join(HERE, 'tslaws', f), '16')
        w, t = V.check_twostar(M, npairs, mode, ent)
        res.append((seen[tuple(tuple(r) for r in M)], w, t, f))
    assert len(res) == ncl == len(set(r[0] for r in res)) == 12, 'census mismatch'
    ok = all(NOUT * w < t for i, w, t, f in res)
    i, w, t, f = max(res, key=lambda r: Fr(r[1], r[2]))
    print('two colours of degree 5: %d class laws; worst p = %s, %d p = %.6f' % (len(res), Fr(w, t), NOUT, NOUT * w / t))
    print('n=16 two colours of degree 5, N_out=23:', 'CERTIFIED' if ok else 'FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
