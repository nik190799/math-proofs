#!/usr/bin/env python3
"""
sharpness.py -- lower-bound examples.  For each r, finds a residue a such that
E = {a, a+1} mod N, N = T+1, satisfies: union_{j<=r} jE = Z/N (Reach), and reports |jE| = j+1 < N
for j < T (so jB is not cofinite) and T.E = Z/N.  Then checks on the integers, for the set
B = {n >= 1 : n mod N in E}, that every n in [n0, X] is a sum of at most r elements and finds the
largest n <= X that is not a sum of exactly T-1 elements (X = 40 N T).
usage: python3 sharpness.py [rmin=2] [rmax=15]
"""
import sys
rmin = int(sys.argv[1]) if len(sys.argv) > 1 else 2
rmax = int(sys.argv[2]) if len(sys.argv) > 2 else 15
for r in range(rmin, rmax + 1):
    T = r * (r + 4) // 3
    N = T + 1
    good = []
    for a in range(1, N - 1):
        cov = set()
        for j in range(1, r + 1):
            cov |= {(j * a + i) % N for i in range(j + 1)}       # jE = ja + [0, j]
        if len(cov) == N:
            good.append(a)
    a = good[0]
    # integer check
    X = 40 * N * T
    B = [n for n in range(1, X + 1) if n % N in (a, a + 1)]
    full = (1 << (X + 1)) - 1
    lev = [0, sum(1 << n for n in B)]
    for j in range(2, T + 1):
        cur = 0
        prev = lev[-1]
        # (j)B = (j-1)B + B ; B is periodic, so use B = {a, a+1} + N*[0, oo): shift by a, a+1 then spread by N
        cur = (prev << a) | (prev << (a + 1))
        k = N
        while k <= X:                  # close under +N by doubling
            cur |= cur << k
            cur &= full
            k *= 2
        lev.append(cur & full)
    cover = 0
    for j in range(1, r + 1):
        cover |= lev[j]
    miss = full & ~cover & ~1
    n0 = miss.bit_length()
    missT1 = (full & ~lev[T - 1]).bit_length() - 1
    missT = (full & ~lev[T]).bit_length() - 1
    print("r = %2d  T = %3d  N = %3d  admissible a: %s ; B = {%d,%d} mod %d: at most r summands from n0 = %d on (checked to %d);"
          " largest n <= X not in (T-1)B: %d (X = %d); largest n not in T.B: %d"
          % (r, T, N, good, a, a + 1, N, n0, X, missT1, X, missT))
