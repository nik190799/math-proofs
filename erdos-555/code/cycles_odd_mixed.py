#!/usr/bin/env python3
"""Checks for "The Ramsey number of long odd cycles of different lengths, with
explicit conditions" (proof-cycles-odd-mixed.md).

Run:  python3 -I cycles_odd_mixed.py               all checks, then all planted faults
      python3 -I cycles_odd_mixed.py --fault NAME  one planted fault (must exit with 1)
      python3 -I cycles_odd_mixed.py --list        names of the planted faults

Standard library only.  These checks are not part of the proof.  The sizes are checked
for the smallest allowed l and min l_i; larger values are covered by the text (the size of
g by the monotone argument in Section 7 of the equal-length page).

Arithmetic: integers and fractions.  Logarithms are the only irrational numbers.
Decimal.ln is correctly rounded; we take the next decimal below and above it, so every
logarithm is a pair of fractions that encloses the true value, and each inequality is
checked with the end of the enclosure that makes it harder.

Exit code 0: every check passed and every planted fault was caught.  Otherwise 1.
"""
import sys
import time
from fractions import Fraction as Fr
from itertools import combinations, product, permutations
from decimal import Decimal, Context, localcontext, ROUND_FLOOR, ROUND_CEILING

T0 = time.time()
KMAX = 400
DIG = 60

TRUE = dict(
    min_add=45,       # min l_i >= 2^(4k + min_add)
    max_add=182,      # l >= 2^(12k + max_add)
    big=Fr(1),        # cleaning uses the mixing parts with more than big*l points
    step=16,          # the induction for (1) compares q(k+1) with step*q(k)
    path=3,           # (E2): the last path has 2l_j - 1 - path*t edges
    w=Fr(1978, 1000),  # |W_sigma| >= w*l
    k5good=((3, 3),),  # pairs of thresholds for which K_5 has a good colouring
    recolour=False,   # Proposition 3: recolour one edge of K_5
    extra=0,          # Proposition 3: extra points claimed
)
FAULTS = {
    "min": dict(min_add=44),
    "max": dict(max_add=170),
    "parts": dict(big=Fr(1, 2)),
    "step": dict(step=15),
    "parity": dict(path=2),
    "w": dict(w=Fr(9, 10)),
    "k5": dict(k5good=((3, 3), (3, 5))),
    "recolour": dict(recolour=True),
    "points": dict(extra=1),
}


def ln(n):
    """enclosure (lower, upper) of ln n for an integer n >= 2, as fractions"""
    lo = Context(prec=DIG, rounding=ROUND_FLOOR).create_decimal(n)
    hi = Context(prec=DIG, rounding=ROUND_CEILING).create_decimal(n)
    with localcontext() as c:
        c.prec = DIG
        a, b = lo.ln().next_minus(), hi.ln().next_plus()
    return Fr(a), Fr(b)


LN2 = ln(2)


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -((-x.numerator) // x.denominator)


def lam(k):
    """enclosure of Lambda = (3k+38) ln 2 + 2 ln k"""
    a = ln(k)
    return tuple((3 * k + 38) * LN2[i] + 2 * a[i] for i in (0, 1))


def q(k):
    """enclosure of q(k) = 5 Lambda / (2 rho)"""
    c = Fr(5, 2) * k ** 2 * 2 ** (3 * k + 38)
    return tuple(c * x for x in lam(k))


# ------------------------------------------------ 1. the condition on the short lengths
def check_min(p):
    bad = []
    add = p["min_add"]
    table = {2: 524, 3: 567, 4: 606}                    # ten times the bounds for log_2 q(k)
    for k, v in table.items():
        if not (q(k)[1] ** 10 < 2 ** v and v <= 10 * (4 * k + add)):
            bad.append("table k=%d" % k)
    # the monotone argument: Lambda/k decreases, and the factor is below step
    if not 2 - 38 * LN2[0] < 0:
        bad.append("sign of the derivative")
    if not 8 * Fr(5, 4) ** 3 < p["step"]:
        bad.append("8*(5/4)^3 < step")
    for k in range(2, KMAX + 1):
        if not lam(k + 1)[1] * k < lam(k)[0] * (k + 1):
            bad.append("Lambda/k decreases, k=%d" % k)
        if k >= 4 and not q(k + 1)[1] <= 8 * Fr(k + 1, k) ** 3 * q(k)[0]:
            bad.append("quotient, k=%d" % k)
        if not q(k)[1] <= 2 ** (4 * k + add):
            bad.append("(1), k=%d" % k)
    return bad


# ------------------------------------------------ 2. the sizes in Sections 3 to 5
def sizes(k, p):
    l = 2 ** (12 * k + p["max_add"])
    lmin = 2 ** (4 * k + p["min_add"])
    rinv = k ** 2 * 2 ** (3 * k + 38)                   # 1/rho, an integer
    rho = Fr(1, rinv)
    eta = Fr(1, k * 2 ** (k + 34))
    s = floor(5 * lam(k)[1] * rinv)                     # upper bound for s
    tiny = Fr(l, 10 ** 6)
    n1 = 2 ** k * l + 1
    r = ceil(4 * rinv ** 2 * ln(n1 ** 2 * s)[1])
    g = (s - 1) * r                                     # upper bound for g(2^k l + 1)
    big = floor(p["big"] * l)
    out = [
        ("rho <= 1/250", rinv >= 250),
        ("2 l_i >= s", 2 * lmin >= s),
        ("size of g", g * k * 2 ** (2 * k + 35) <= l),
        ("g <= l", g <= l),
        ("fewer than 2^k mixing parts", 2 ** k * (big + 1) > n1),
        ("R*", k * 2 ** k * g <= Fr(l, 2 ** (k + 35)) <= tiny),
        ("(Q4)", k * 4 ** k * 2 ** (k + 3) <= tiny),
        ("(E2) forbidden points", 100 * 2 ** (k + 2) <= l),
        ("(E2) length >= 2", 2 * lmin - 1 - 3 * (2 ** (k - 1) - 1) >= 2),
        ("2m <= 2.001 l", 2000 * (l + g) <= 2001 * l),
    ]
    for e in (0, 1):
        n = 2 ** k * l + e
        mlo, mhi = Fr(n, 2 * (l + g)), Fr(n, 2 * l)     # enclosure of M
        b = 4 * k * rho * mhi ** 2 + mhi / (2 * l)      # upper bound for beta'
        dele = 2 * k * rho * n ** 2
        out += [
            ("M, e=%d" % e, 2 ** (k - 1) * (1 - Fr(g, l)) <= mlo and mhi <= 2 ** (k - 1) + Fr(1, 2 * l)
             and mhi <= 2 ** (k - 1) + Fr(1, 100)),
            ("beta', e=%d" % e, b < eta / 8),
            ("H(y), e=%d" % e, 2 ** k - 2 * mlo + 4 * b <= eta),
            ("|v-x*|, e=%d" % e, Fr(1, 100) + b <= Fr(101, 10000)),
            ("Del, e=%d" % e, dele <= Fr(l * l, k * 2 ** (k + 36))),
            ("Bad, e=%d" % e, 2000 * dele / l <= tiny),
        ]
    return [name for name, ok in out if not ok]


def check_sizes(p):
    return ["%s, k=%d" % (n, k) for k in range(2, KMAX + 1) for n in sizes(k, p)]


# ------------------------------------------------ 3. constants in units of l, and lengths
def check_constants(p):
    bad = []
    d, t6 = Fr(101, 10000), Fr(1, 10 ** 6)
    small = Fr(1, 10 ** 60)                             # 1/l is smaller than this
    w = p["w"]
    u = Fr(3977, 1000)
    tests = [
        ("V_tau in (P1), lower", 2 * (2 - d) >= Fr(3979, 1000)),
        ("V_tau in (P1), upper", (2 + d) * Fr(2001, 1000) <= Fr(403, 100)),
        ("U' and U in (P1)", Fr(3979, 1000) - 2 * t6 >= Fr(3978, 1000)
         and Fr(3978, 1000) - Fr(1, 1000) >= u and u / 2 > Fr(2, 1000)),
        ("Kopylov", max(2 + Fr(21, 10) * small, Fr(403, 100) - Fr(1, 2)) <= Fr(354, 100)),
        ("count in (P1)", u * (u / 2 - 1) - u / 2000 - u / 2 * small
         >= u * Fr(988, 1000) - Fr(3, 1000) > Fr(392, 100) > Fr(354, 100)),
        ("W in (Q1)", 2 * (1 - d) - 3 * t6 >= Fr(1978, 1000)),
        ("Z in (Q1)", d * Fr(2001, 1000) + 3 * t6 <= Fr(21, 1000)),
        ("common neighbours in (Q3)", w > Fr(2, 1000) + 2 * small),
        ("paths in (Q3)", w > 1 + Fr(1, 1000) + 2 * small),
        ("zigzags in (Q5)", w > 1 + Fr(1, 100) + Fr(2, 1000) + 3 * small),
        ("outside points in (E3)", 2 * (2 - w + small) < w),
    ]
    bad += [n for n, ok in tests if not ok]
    # the lengths in (E2), small numbers
    for lj in range(70, 100):
        for t in range(1, 32, 2):
            z = 2 * lj - 1 - p["path"] * t
            if z % 2 or not 2 <= z <= 2 * lj or t + 2 * t + z + 2 != 2 * lj + 1:
                bad.append("(E2) length, l_j=%d, t=%d" % (lj, t))
    # the arrangement in (E3): o outside points on a cycle with n points, 2o < n
    for n in range(3, 60, 2):
        for o in range(0, (n + 1) // 2):
            pos = set(range(0, 2 * o, 2))
            if len(pos) != o or any(i in pos and (i + 1) % n in pos for i in range(n)):
                bad.append("(E3) arrangement n=%d o=%d" % (n, o))
    return bad


# ------------------------------------------------ 4. two colours on K_5
def check_k5(p):
    """for which thresholds (a,b) has K_5 a colouring without an odd cycle of length
    <= a in colour 0 and <= b in colour 1?  All 1024 colourings are tried."""
    idx = {e: i for i, e in enumerate(combinations(range(5), 2))}
    cyc = {}
    for c in (3, 5):
        cyc[c] = {sum(1 << idx[tuple(sorted((v[i], v[(i + 1) % c])))] for i in range(c))
                  for v in permutations(range(5), c)}
    if (len(cyc[3]), len(cyc[5])) != (10, 12):
        return ["number of cycles in K_5"]
    upto = {3: cyc[3], 5: cyc[3] | cyc[5]}
    good = {ab for ab in product((3, 5), repeat=2)
            if any(all(m & c != c for c in upto[ab[0]]) and all(~m & c != c for c in upto[ab[1]])
                   for m in range(1024))}
    return [] if good == set(p["k5good"]) else ["thresholds %s" % sorted(good)]


# ------------------------------------------------ 5. the construction of Proposition 3, f = 2
def construction(l, k):
    """complete graph J of Section 2 for the colours 2..k-1 (k-2 colours; colour 2 is on
    K_{2l}), put into a K_5 with the colours 0 and 1.  Returns points and colour function."""
    size = 2 * l * 2 ** (k - 3)

    def inner(a, b):
        a, b = a // (2 * l), b // (2 * l)
        return 2 if a == b else 2 + (a ^ b).bit_length()

    return 5 * size, size, inner


def check_prop3(p):
    bad = []
    five = {(a, b): 0 if (b - a) in (1, 4) else 1 for a, b in combinations(range(5), 2)}
    if p["recolour"]:
        five[(0, 2)] = 0
    for k, lmax in ((3, 4), (4, 2), (5, 1)):
        for l in range(1, lmax + 1):
            n, size, inner = construction(l, k)
            if n != 2 ** k * l + 2 ** (k - 2) * l + p["extra"]:
                bad.append("number of points k=%d l=%d" % (k, l))
            adj = [[0] * n for _ in range(k)]
            for a, b in combinations(range(n), 2):
                x, y = a // size, b // size
                c = inner(a % size, b % size) if x == y else five[(x, y)]
                adj[c][a] |= 1 << b
                adj[c][b] |= 1 << a
            for c in (0, 1):                            # these colours: C_3 is forbidden
                if any(adj[c][a] & adj[c][b] for a, b in combinations(range(n), 2) if adj[c][a] >> b & 1):
                    bad.append("triangle in colour %d, k=%d l=%d" % (c, k, l))
            for c in range(2, k):                       # components: at most 2l points or bipartite
                side = {}
                for a in range(n):
                    if a in side:
                        continue
                    side[a], stack, comp, odd = 0, [a], 1, False
                    while stack:
                        v = stack.pop()
                        for u in range(n):
                            if adj[c][v] >> u & 1:
                                if u not in side:
                                    side[u] = 1 - side[v]
                                    comp += 1
                                    stack.append(u)
                                elif side[u] == side[v]:
                                    odd = True
                    if odd and (c != 2 or comp > 2 * l):
                        bad.append("colour %d, k=%d l=%d" % (c, k, l))
    return bad


CHECKS = [
    ("condition on min l_i, 2 <= k <= %d, table and induction" % KMAX, check_min),
    ("sizes in Sections 3 to 5, 2 <= k <= %d, e = 0 and 1" % KMAX, check_sizes),
    ("constants in units of l, lengths in (E2), arrangement in (E3)", check_constants),
    ("all colourings of K_5 with two colours", check_k5),
    ("construction of Proposition 3 for f = 2, small cases", check_prop3),
]


def run(p, quiet=False):
    """number of failed groups"""
    failed = 0
    for name, f in CHECKS:
        bad = f(p)
        failed += bool(bad)
        if bad or not quiet:
            print("%-6s %s%s [%.1fs]" % ("FAILED" if bad else "ok", name,
                  ": " + "; ".join(bad[:3]) if bad else "", time.time() - T0), flush=True)
    return failed


def main(argv):
    if argv == ["--list"]:
        print("\n".join(FAULTS))
        return 0
    if len(argv) == 2 and argv[0] == "--fault" and argv[1] in FAULTS:
        print("planted fault:", argv[1])
        return 1 if run(dict(TRUE, **FAULTS[argv[1]])) else 0
    if argv:
        print(__doc__)
        return 2
    failed = run(TRUE)
    # the planted faults are run with fewer k, to save time
    global KMAX
    KMAX = 12
    missed = 0
    for name, change in FAULTS.items():
        p = dict(TRUE, **change)
        caught = [f.__name__ for _, f in CHECKS if f(p)]
        missed += not caught
        print("%-6s planted fault '%s' %s" % ("ok" if caught else "FAILED", name,
              "is caught by " + ", ".join(caught) if caught else "is NOT caught"))
    print("time %.1f s" % (time.time() - T0))
    if failed or missed:
        print("FAILED: %d groups, %d faults missed" % (failed, missed))
        return 1
    print("all checks passed, all planted faults caught")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
