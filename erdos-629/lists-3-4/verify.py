#!/usr/bin/env python3
"""Reproduces every computer step of proof.md.  Needs g++ with OpenMP.  Usage: python3 verify.py [i k]"""
import os, subprocess, sys, tempfile, time
from itertools import combinations, product
here = os.path.dirname(os.path.abspath(__file__))
FANO = "abc ade cdf bef bdg ceg afg".split()
# label in proof.md, arguments S N P Q CAP of serve.cpp, expected number of served families
FANO_RUN = "3 7 8 0 99"
RUNS = [("C1", "3 3 13 0 99", 0), ("C1", "3 4 12 0 99", 0), ("C1", "3 5 11 0 99", 0), ("C1", "3 6 10 0 99", 0), ("C1", FANO_RUN, 1),
        ("C2", "4 5 0 21 99", 0), ("C2", "4 3 7 11 99", 0), ("C2", "4 3 8 9 99", 0), ("C2", "4 4 5 12 99", 0), ("C2", "4 5 4 10 99", 0), ("C2", "4 6 3 10 99", 0)]
# C3: r, K, mu, {(delta, q): number of families}
C3 = [(6, 2, 12, {(5, 13): 0, (6, 12): 6, (7, 11): 12}), (7, 3, 10, {(5, 12): 0, (6, 11): 3, (7, 10): 30}),
      (7, 2, 14, {(4, 13): 0, (5, 12): 1, (6, 11): 11, (7, 10): 36}), (8, 4, 8, {(5, 11): 0, (6, 10): 2}),
      (8, 3, 11, {(3, 13): 0, (4, 12): 1, (5, 11): 114, (6, 10): 691}), (9, 4, 9, {(4, 11): 0, (5, 10): 32}),
      (9, 3, 12, {(3, 12): 0, (4, 11): 88, (5, 10): 2116}), (10, 4, 10, {(3, 11): 0, (4, 10): 79}),
      (10, 3, 14, {(3, 11): 0, (4, 10): 415}), (11, 4, 11, {(2, 11): 0, (3, 10): 6})]
RUNS += [("C3", "4 %d %d %d %d %d %d" % (r - K, dl, q, K, 72 + 3 * r, mu), w) for r, K, mu, t in C3 for (dl, q), w in t.items()]
# C4: d, a, n -> r = 24-d-n
for d, a in ((8, 4), (7, 4), (6, 4), (5, 5), (4, 6), (3, 7), (2, 7)):
    for n in range(7 if d == 8 else 3, 11 if d == 2 else 10):
        if n < 9 or d < 4:
            r = 24 - d - n
            RUNS.append(("C4", "3 %d %d %d %d %d 0" % (n, r - a, a, d, 72 + 3 * r), None))
RUNS.append(("C4", "3 9 0 0 8 105 0", None))       # n = 9, d = 4..8 together
# optional: "verify.py i k" does only the runs number i, i+k, i+2k, ... (to split the work over several machines)
if len(sys.argv) == 3:
    RUNS = RUNS[int(sys.argv[1])::int(sys.argv[2])]

def is_jam(L, R):
    V = sorted(set("".join(L + R))); bit = {v: 1 << i for i, v in enumerate(V)}
    l = [sum(bit[c] for c in s) for s in L]; r = [sum(bit[c] for c in s) for s in R]
    return all(any(not s & red for s in l) or any(s & red == s for s in r) for red in range(1 << len(V)))

ok = True
def report(name, good):
    global ok
    ok &= good
    print(("ok    " if good else "FAIL  ") + name, flush=True)

J1 = ("012 018 037 046 059 134 159 167 236 247 259 368 478 589".split(), "0128 0357 0379 0456 0469 1345 1349 1567 1679 2368 2478".split())
A, B = ("ab", "cd", "ef"), ("gh", "ij", "kl")
J2 = (["".join(t) for X in (A, B) for t in product(*X)], [x + y for x in A for y in B])
for name, (L, R) in (("jam of 14 + 11", J1), ("jam of 16 + 9", J2)):
    report("upper bound: " + name, len(L) + len(R) == 25 and all(len(s) == 3 for s in L) and all(len(s) == 4 for s in R) and is_jam(L, R))

with tempfile.TemporaryDirectory() as d:
    exe, ext_r, ext_l = (os.path.join(d, x) for x in ("serve", "extendR", "extendL"))
    for prog in (exe, ext_r, ext_l):
        subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-fopenmp", "-o", prog, os.path.join(here, os.path.basename(prog) + ".cpp")], check=True)
    def complete(prog, K, p, q, P, E, M, families):      # returns (bases, completions, passing the filter, served)
        out = subprocess.run([prog] + [str(z) for z in (K, p, q, P, E, M)], input="\n".join(families) + "\n", capture_output=True, text=True, check=True).stdout
        return [int(w.strip(",")) for w in out.splitlines()[-1].split(":")[1].replace(",", " ").split() if w.isdigit()], out.splitlines()[-1]
    # controls: the program must find families that are known to be served
    for args, want in (("4 2 15 0 99", 0), ("4 2 16 0 99", 1), ("3 6 11 0 99", 1), ("3 3 27 0 99", 1), ("3 3 26 0 99", 0)):
        out = subprocess.run([exe] + args.split(), capture_output=True, text=True, check=True).stdout
        report("control " + args, int(out.split("served ")[1].split()[0]) == want)
    L, R = J2                                      # the jam of 16 + 9 must be rebuilt by both completion programs
    res, text = complete(ext_r, 3, 4, 12, 12, 999, 0, [" ".join(s for s in R if "a" not in s)])
    report("control " + text, res[3] > 0)
    res, text = complete(ext_l, 4, 3, 6, 9, 999, 0, [" ".join(s for s in L if "a" not in s)])
    report("control " + text, res[3] > 0)
    for label, args, want in RUNS:
        t = time.time()
        out = subprocess.run([exe] + args.split(), capture_output=True, text=True, check=True).stdout
        found = int(out.split("served ")[1].split()[0])
        good = want is None or found == want
        if args == FANO_RUN:
            fam = [frozenset(s) for s in out.splitlines()[1].split()]
            good &= len(set().union(*fam)) == 7 and all(len(x & y) == 1 for x, y in combinations(fam, 2))   # a Fano plane
        report("%s  %s  (%.0f s)" % (label, out.splitlines()[0], time.time() - t), good)
        fams, a = out.splitlines()[1:], [int(z) for z in args.split()]
        if label == "C3" and want:
            K, p, q, E, mu = a[4], a[2], a[3], a[5], a[6]
            res, text = complete(ext_r, K, p, q, q, E, mu, fams)
            report("C3  " + text, res[0] == want and res[3] == 0)
        if label == "C4" and found:
            for d, p, four in ([(4, 5, 6), (5, 5, 5), (6, 5, 4), (7, 4, 4), (8, 3, 4)] if a[2] == 0 else [(a[4], a[2], a[3])]):
                res, text = complete(ext_l, d, p, four, p + four, 72 + 3 * (p + four), 0, fams)
                report("C4  " + text, res[3] == 0 and (a[2] == 0 or res[0] == found))
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
sys.exit(not ok)
