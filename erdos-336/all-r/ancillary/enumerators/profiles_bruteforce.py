#!/usr/bin/env python3
"""
profiles_bruteforce.py -- TS1(r) by brute force for small r, without any certificate.
Enumerates all (r+1)! profiles b (b_d in {0} u [1, r+1-d]), and lists those that are 1-bad and
T-run-free (run-freeness by exhaustive breadth-first search over multisets of generators).
Uses the definitions coded in ts1_rules.py (not those of checker.py), so for r = 6 (and 7)
it is an independent confirmation of what the certificates assert.
usage: python3 profiles_bruteforce.py rmax        (rmax <= 7; r = 7 takes a few minutes)
"""
import sys, itertools
from ts1_rules import one_bad, find_run, T_
rmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
for r in range(2, rmax + 1):
    T = T_(r)
    nprof = nbad = 0
    exc = []
    for tail in itertools.product(*[range(0, r + 2 - d) for d in range(1, r + 1)]):
        b = (0,) + tail
        nprof += 1
        if one_bad(b, r):
            nbad += 1
            if find_run(b, r, T) is None:
                exc.append(tail)
    print("r = %d, T = %d: %d profiles, %d 1-bad, %d of them T-run-free%s"
          % (r, T, nprof, nbad, len(exc), ": " + str(exc) if exc else "  => TS1(%d) holds" % r), flush=True)
