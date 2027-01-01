#!/usr/bin/env python3
"""Checks for the page ../proof-cycles-many-colours-explicit.md ("the text").

Run:  python3 cycles_many_colours_explicit.py

Used by the proof
  Part 1  the printed table: any two different cards meet (Section 2)
  Part 2  the numbers of one block, recomputed state by state from the labels:
          loads, the fillers that a main card does not meet, (3), (4), the surplus
  Part 3  the two templates: (5), (6) and the numbers in the table of Section 4
  Part 4  the conditions (C1) to (C9) at q0, in the form with the upper bounds
          of Section 9, which implies them for every q >= q0; the value of k0
Tests only (the text proves the statements by hand)
  Part 5  hub sets, Lemma 4, Lemma 5 and the colouring of blocks in small cases
  Part 6  damaged input must be rejected

Arithmetic: integers and fractions.  Logarithms and exponentials come from the
module decimal, whose ln and exp are correctly rounded; each value is replaced
by a rational lower and a rational upper bound.  Standard library only.
The exit status is 0 only if every check holds.
"""
import random
import sys
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb, isqrt

# One row for each card: main colours 0..11, labels F_0..F_11, the number r.
# Main colours: * own colour (value 1), P or A value 0 at that label, t third.
# Labels F: # value 1, 0 value 0, - not used.
TABLE = """
U0  *PPPAAPAAPAt 000--------- 0
U1  t*PPPAPAAAPA -000-------- 0
U2  At*PPPAAPAPP --000------- 0
U3  AAt*PPPPAPAA ---000------ 0
U4  PAAt*PPPPAAP ----000----- 0
U5  PPAAt*PPAAAA -----000---- 0
U6  AAPAAt*PPPPP ------000--- 0
U7  PPPAAAt*PPAA --0----000-- 0
U8  PPAPAPAt*PPA --------000- 1
U9  APPAPPAAt*PP ---------000 0
U10 PAAPPPAPAt*P 0---------00 0
U11 PPAPAPAPPAt* 00---------0 0
X0  *PAAPPtPPAtt #----------0 1
X1  *tttPPtPPAPA -#-00------- 0
X2  t*PAAPtPPPtt 0#-------0-- 0
X3  A*tttPttPPAP --#-00-0-0-- 0
X4  tt*PAAPAtPtt -0#------000 0
X5  PA*tttPPtPAA ---#-00----- 0
X6  Ptt*PAAtPtPP --0#-------0 0
X7  PPA*ttttPtPP ----#-0000-- 0
X8  tPtt*PAAAPPt 0--0#------- 1
X9  APPA*ttttPPA -----#-00--- 0
X10 ttPtt*PAPPPP 00--0#------ 0
X11 AAPPA*ttPPPP ------#----- 3
X12 PPtPtt*PtAtA -00--0#----- 0
X13 PPAPPA*ttttt 00-----#-000 0
X14 tttPPtt*PAPP 00-0--0#---- 0
X15 AAtPPPA*ttPP ---0----#--- 2
X16 ttPtPAtt*PtP -000---0#--0 0
X17 AtPtPtPA*ttP ---0-00--#-0 0
X18 PttPAAPtt*PA ---0----0#-- 0
X19 PAtPttPPA*tt ---000----#- 0
X20 tPPAAAPAtt*P -0-------0#- 2
X21 tPPtttPAPA*t -0--000----# 0
X22 PAPtPAPAttt* ----0-----0# 1
X23 ttPAPtPtAPA* #-0--------- 0
"""
QUADS = ((0, 12, 16, 20), (11, 15, 19, 23))      # numbers of cells
FREE = (1, 1, 1, 1, 47, 1, 1, 1, 2, 47, 1, 47)   # free lines of the main colours
C, N, L, M = 12, 23, 4048, 200
THETA = -410                                     # the value-0-at-P side weighs q-THETA
Q0 = 3200000000000000000
K_ZERO = 421092986271999999868440949588


class Bad(Exception):
    pass


def need(ok, what):
    if not ok:
        raise Bad(what)


# ---------------------------------------------------------------- Part 1
def parse(text):
    rows, r = {}, {}
    for line in text.split("\n"):
        if line.strip():
            name, main, f, extra = line.split()
            y = (name[0], int(name[1:]))
            need(y not in rows, "card twice")
            rows[y], r[y] = (main, f), int(extra)
    return rows, r


def own(y):
    return y[1] if y[0] == "U" else y[1] // 2


def fcol(y):
    return (y[1] + 1) // 2 % C


def table_labels(rows, quads):
    """label -> twice the value (0, 1, 2) for each card; the private labels (third) are left out"""
    need(sorted(rows) == sorted([("U", i) for i in range(C)] + [("X", x) for x in range(2 * C)]),
         "the 36 cards")
    for s in quads:
        need(len(set(s)) == len(s) == 4 and all(0 <= x < 2 * C for x in s), "quads")
    out = {}
    for y, (main, f) in rows.items():
        need(len(main) == C == len(f) and set(main) <= set("PAt*") and set(f) <= set("#0-"), "row")
        need([j for j in range(C) if main[j] == "*"] == [own(y)], "own colour")
        need([j for j in range(C) if f[j] == "#"] == ([fcol(y)] if y[0] == "X" else []), "value 1 at F")
        d = {}
        for j in range(C):
            if main[j] in "PA":
                d[main[j], j] = 0
            if f[j] != "-":
                d["F", j] = 2 if f[j] == "#" else 0
        d["P" if y[0] == "U" else "A", own(y)] = 2
        for n, s in enumerate(quads):
            if y[0] == "X" and y[1] in s:
                d["quad", n] = 1
        out[y] = d
    return out


def meets(d, e):
    """number of common labels at which the two values have sum at least 1"""
    if len(e) < len(d):
        d, e = e, d
    return sum(1 for lab, val in d.items() if lab in e and val + e[lab] >= 2)


def check_table(rows, quads):
    lab = table_labels(rows, quads)
    for y, z in combinations(lab, 2):
        # the proof needs "at least once"; "exactly once" makes every damage visible
        need(meets(lab[y], lab[z]) == 1, "pair %s %s" % (y, z))
    return lab


# ---------------------------------------------------------------- Part 2
def block(rows, r, quads, free):
    """weights of the states from (2), (3), (4)"""
    d = Q(2, L)
    w = {y: Q(1) if y[0] == "U" else Q(1, 2) for y in rows}
    t = {y: rows[y][0].count("t") for y in rows}
    m = {y: C - rows[y][1].count("-") + sum(y[0] == "X" and y[1] in s for s in quads) + r[y] for y in rows}
    rho = {y: 2 - w[y] / N for y in rows}
    need(all(t[y] + r[y] >= 1 and r[y] >= 0 for y in rows), "every copy has a line")
    own_w = {y: (t[y] + r[y]) * rho[y] for y in rows}
    a, b, g = [], [], [Q(0)] * C
    for j in range(C):
        ua = sum(N * rho[y] for y in rows if y[0] == "U" and rows[y][0][j] == "t")
        xb = sum(N * rho[y] for y in rows if y[0] == "X" and rows[y][0][j] == "t")
        u = ("U", j)
        b.append(2 - d - THETA + own_w[u] - m[u])
        a.append(ua + xb + 2 * free[j] - b[j])
        need(free[j] >= 0 and a[j] >= ua and b[j] >= xb, "lines of colour %d are covered" % j)
    for y in rows:
        if y[0] == "X":
            g[fcol(y)] = max(g[fcol(y)], a[own(y)] - THETA - own_w[y] + m[y])
    ex = {k: sum(r[y] * N * rho[y] for y in rows if y[0] == k) for k in "UX"}
    need(all((x * L).denominator == 1 for x in a + b + g + list(rho.values())), "multiples of 1/L")
    need(min(a + b + g) > 0 and max(m.values()) <= 7, "positive weights, m at most 7")
    return dict(w=w, t=t, m=m, rho=rho, a=a, b=b, g=g, ex=ex, E=sum(g) + ex["U"] + ex["X"],
                own=own_w, free=free, r=r)


def classes(rows, r, B):
    """All states of fillers: (weight, coefficient of q in the weight, labels of a filler).
    The fillers of one line are one class, or two on a free line."""
    allA = {("A", j): 0 for j in range(C)}
    allP = {("P", j): 0 for j in range(C)}
    out = []

    def line(name, j, side, weight):
        base = dict(allA if side == "a" else allP)
        if j is not None:
            del base["A" if side == "a" else "P", j]
        base[name] = 1                                         # twice the value 1/2
        out.append((weight, 0, base))
    resta, restb = list(B["a"]), list(B["b"])
    for y in rows:
        for m in range(N):
            for j in range(C):
                if rows[y][0][j] == "t":
                    line((y, j, m), j, "a" if y[0] == "U" else "b", B["rho"][y])
                    if y[0] == "U":
                        resta[j] -= B["rho"][y]
                    else:
                        restb[j] -= B["rho"][y]
            for h in range(r[y]):
                line((y, "extra", h, m), None, "a" if y[0] == "U" else "b", B["rho"][y])
    for j in range(C):
        for n in range(B["free"][j]):
            x = min(Q(2), resta[j])
            resta[j] -= x
            restb[j] -= 2 - x
            line(("free", j, n), j, "a", x)
            line(("free", j, n), j, "b", 2 - x)
        need(resta[j] == restb[j] == 0, "free lines are filled exactly")
    for f in range(C):
        base = dict(allP)
        base["F", f] = 0
        out.append((B["g"][f], 0, base))
    wa = sum(x for x, _, d in out if ("A", 0) in d or ("A", 1) in d)
    wp = sum(x for x, _, d in out if ("P", 0) in d or ("P", 1) in d)
    out.append((-2 + Q(2, L) + THETA - wa, 1, allA))       # state (+)
    out.append((-THETA - wp, 1, allP))                     # state (-)
    need(sum(x for x, _, _ in out) == -2 + Q(2, L) and sum(n for _, n, _ in out) == 2, "total 2q-2+d")
    return out


def check_block(rows, r, quads, free):
    lab = table_labels(rows, quads)
    B = block(rows, r, quads, free)
    cl = classes(rows, r, B)
    load = {}
    for x, n, d in cl:
        need(n or x >= 0, "negative weight")
        for l, val in d.items():
            if val:
                load[l] = load.get(l, 0) + x * val / 2
    nlines = len(load)
    surplus = sum(2 * x * (2 * x - Q(1, L)) for x in load.values()) - 2 * B["E"]
    for y in rows:
        for m in range(N):
            d = dict(lab[y])
            for j in range(C):
                if rows[y][0][j] == "t":
                    d[y, j, m] = 1
            for h in range(r[y]):
                d[y, "extra", h, m] = 1
            for l, val in d.items():
                if val:
                    load[l] = load.get(l, 0) + B["w"][y] / N * val / 2
            if m == 0:                       # the copies differ only in the names of their lines
                unmet = [(x, n) for x, n, e in cl if not meets(d, e)]
                need(sum(n for _, n in unmet) == 1, "one side is not met")
                un = sum(x for x, _ in unmet)
                need(un <= -B["m"][y], "a main card misses too many fillers")
                need(un > -B["m"][y] - 1, "waste below 1")
                if y[0] == "U":
                    need(un == -B["m"][y], "equality for U")
    need(all(x == 1 for x in load.values()), "loads are 1")
    need(len(load) == nlines + 3 * C + len(quads), "labels with positive values")
    B["lines"], B["surplus"], B["K0"] = nlines, surplus, L * (sum(B["a"]) + sum(B["b"]) + B["E"])
    need(B["K0"].denominator == 1, "K0")
    return B


# ---------------------------------------------------------------- Part 3
# even lines of the four kinds (y,j,m) with y=U; with y a cell; extra, y=U; extra, y a cell; free;
# and the number of even places in the states (g_f)
TEMPLATES = ((138, 116, 11, 0, 0, 1969639), (138, 115, 11, 0, 0, 1977647))
S_EVEN = (65729576, 1253164)
LABELLED = ((2056759, 21882521), (2064767, 21874513))
TOTAL = 4892008
LPAR, HMAX, GAMMA = 2762, 21882521, 2 * 65729576 - 4892008


def check_templates(rows, r, B, templates):
    U, X = ("U", 0), ("X", 0)
    tU = sum(B["t"][y] for y in rows if y[0] == "U") * N
    tX = sum(B["t"][y] for y in rows if y[0] == "X") * N
    rU = sum(r[y] for y in rows if y[0] == "U") * N
    rX = sum(r[y] for y in rows if y[0] == "X") * N
    cnt = (tU, tX, rU, rX, sum(B["free"]))
    size = tuple(int(x * L) for x in (B["rho"][U], B["rho"][X], B["rho"][U], B["rho"][X], Q(2)))
    gall = int(sum(B["g"]) * L)
    afree = int((sum(B["a"]) - tU * B["rho"][U]) * L)          # fillers (a_j) on free lines
    need(sum(cnt) == B["lines"], "number of lines")
    res = []
    for tt in templates:
        ev, geven = tt[:5], tt[5]
        need(all(0 <= e <= n for e, n in zip(ev, cnt)) and 0 <= geven <= gall and ev[4] == 0, "template")
        odd = tuple(n - e for n, e in zip(cnt, ev))
        p_even = ev[1] * size[1] + ev[3] * size[3] + geven
        a_odd = odd[0] * size[0] + odd[2] * size[2] + afree
        need(p_even - a_odd == L - 1 - L * THETA, "(5)")
        lab = (ev[2] * size[2] + ev[3] * size[3] + geven,
               odd[2] * size[2] + odd[3] * size[3] + gall - geven)
        s = tuple(sum(n * z * (z - 1) // 2 for n, z in zip(side, size)) - L * x
                  for side, x in zip((ev, odd), lab))
        res.append(dict(s=s, lab=lab, lines=(sum(ev), sum(odd)), cnt=cnt, size=size))
    need(all(sum(x["s"]) == TOTAL == L * L * B["surplus"] / 2 for x in res), "sum of s")
    need(tuple(x["s"][0] for x in res) == S_EVEN and S_EVEN[0] >= Q(TOTAL, 2) >= S_EVEN[1], "s even")
    need(tuple(x["lab"] for x in res) == LABELLED and max(map(max, LABELLED)) == HMAX, "labelled places")
    need(max(max(x["lines"]) for x in res) == LPAR, "lines of one parity")
    need(GAMMA >= S_EVEN[0] - S_EVEN[1], "Gamma")
    return res


# ---------------------------------------------------------------- Part 4
LOW = Context(prec=60, rounding=ROUND_FLOOR)
HIGH = Context(prec=60, rounding=ROUND_CEILING)
MID = Context(prec=60, rounding=ROUND_HALF_EVEN)


def dec(x, ctx):
    x = Q(x)
    return ctx.divide(Decimal(x.numerator), Decimal(x.denominator))


def ln(x):
    """rational bounds lo <= ln x <= hi"""
    return (Q(LOW.next_minus(MID.ln(dec(x, LOW)))), Q(HIGH.next_plus(MID.ln(dec(x, HIGH)))))


def exp(lo, hi):
    """rational bounds for exp on [lo, hi]; the lower bound is 0 and the upper one exp(-2000) far to the left"""
    a = Q(0) if lo < -2000 else Q(LOW.next_minus(MID.exp(dec(lo, LOW))))
    b = Q(HIGH.next_plus(MID.exp(dec(max(hi, Q(-2000)), HIGH))))
    return a, b


def power_up(x, n):
    """upper bound for x**n, x > 0"""
    return Q(HIGH.next_plus(HIGH.power(dec(x, HIGH), n)))


EPS, TAU, ETA = Q(1, 2000), Q(1, 200), Q(1, 10)               # epsilon, theta, eta of Section 7
BETA = (1 - Q(1, 2000)) * ((1 - TAU) * (1 - EPS) - ETA)
TICK = Q(1, 10 ** 12)


def lam_of(q):
    lo, hi = ((Q(101, 100) * x + 1) / BETA for x in ln(q))
    n = ceil(lo / TICK)
    need(n == ceil(hi / TICK), "rounding of lambda")
    return n * TICK


def s_of(lam):
    return ceil(Q(10005, 10000) * 2 * L * L * lam)


def g_of(s):
    return ceil(Q(2 * (L * (HMAX + s + 1) + GAMMA), TOTAL))


def conditions(q, B):
    """(C1) to (C9) with the upper bounds lam+, s+, G+, J+ of Section 9; list of (name, left side / right side)"""
    lnq = ln(q)
    half = L * (q - 1) + 1                                      # v/2
    v = 2 * L * q                                               # a little more than the number of fillers
    lam_lo = (Q(101, 100) * lnq[0] + 1) / BETA
    lam = (Q(101, 100) * lnq[1] + 1) / BETA + TICK
    s = Q(10005, 10000) * 2 * L * L * lam + 1
    G = 2 * (L * (HMAX + s + 1) + GAMMA) / TOTAL + 1
    J = G + 2
    p, K = lam / q, 2 * L ** 3
    Phi = J * L * B["E"]
    K0, H0 = B["K0"], 2 * L + 6
    K1 = C + len(QUADS) + N * sum(B["r"].values())
    need(K1 == 267, "number of roles")
    out = []
    base = 2 * L * (LPAR * J + 5)
    need(base >= 2010760, "range of the quoted theorem")
    P = base * (1 + Q(1, 16597))
    out.append(("C1", H0 * (4 * L * P + K0 ** 2 + K0 + 3) / (half - 2)))
    # (C2) is the definition of G(q)
    lam_q = lam_of(q)
    s_q = s_of(lam_q)
    G_q = g_of(s_q)
    need(lam_lo <= lam_q <= lam and s_q <= s and G_q <= G, "upper bounds")
    need(L * (HMAX + s_q + 1) <= Q(G_q * TOTAL, 2) - GAMMA, "(C2)")
    out.append(("C3", 12 * 10 ** 6 * ln(8 * v)[1] / (2 * L * L * lam_lo)))
    out.append(("C4a", 5 * K * p * 2000))
    out.append(("C4b", p * L * M * 2000))
    out.append(("C5a", (L + 3) * J * L * sum(B["g"]) / Q(q, 2)))
    out.append(("C5b", (6 * L * Phi + K1) / q))
    out.append(("C6", L * Phi / (ETA * q)))
    out.append(("C7", (J * HMAX + s + 12) / (EPS * q)))
    # (C8): the bound of Lemma 6 and the expected number of failures
    l1 = Q(101, 100) * lnq[0] + 1
    l2 = (1 - Q(1, 2000)) * lam_lo * ((1 - EPS) / 2 - ETA)
    e = exp(Q(1), Q(1))[1]
    R = lam ** 2 * exp(2 + Q(1, 1000) - l1, 2 + Q(1, 1000) - l1)[1]
    lnz = 2 + 2 * ln(1 / TAU)[1] - l2
    need(R < Q(1, 2) and lnz < ln(Q(1, 2))[0], "R and z below 1/2")
    tail = exp(TAU * (1 - EPS) * q * lnz, TAU * (1 - EPS) * q * lnz)[1]
    H = 2 * exp(-Q(1, 100) * lnq[1] - 1, -Q(1, 100) * lnq[0] - 1)[1] * (1 + e * R / (1 - R)) + 4 * tail
    near = -(1 - Q(1, 2000)) * lam_lo * Q(L, 2) * (1 - ETA)
    fail = (3 * C * N * J * v / 2 + v) * power_up(H, M) + v * (L + 1) * exp(near, near)[1] + Q(1, 8)
    out.append(("C8", fail))
    out.append(("C9", ((G + 1) * 24 * L + 2) / half))
    need(Q(101, 100) * 24 / (BETA * q) < TICK and 2 * TICK * Q(10005, 10000) * 2 * L * L < 1
         and 2 * L < TOTAL, "G grows by at most 1 when q grows by at most 24")
    return out, dict(lam=lam_q, s=s_q, G=G_q, H=H)


def check_conditions(q, B):
    out, num = conditions(q, B)
    for name, ratio in out:
        need(ratio < 1, "(%s) fails at q=%d" % (name, q))
    return out, num


def k_bound(q, G):
    return C * (G + 1) * (L * (q - 1) + 1) + 2 * q


def is_prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


# ---------------------------------------------------------------- Part 5 (tests)
def hub_family(Lx, v):
    fam = set()
    for x in range(v):
        ch = [x + 2 * i for i in range(Lx + 1)]
        fam.add(frozenset(z % v for z in ch[:Lx]))
        for i in range(1, Lx):
            fam.add(frozenset(z % v for z in ch[:i] + ch[i + 1:]))
        for i in range(Lx):
            fam.add(frozenset(z % v for z in ch[:Lx - 1] + [x - 1 + 2 * i]))
    return fam


def test_hubs(rng):
    for Lx in (4, 6, 10):
        v = 2 * Lx * 12 + 2
        fam = hub_family(Lx, v)
        need(len(fam) == 2 * Lx * v and all(len(s) == Lx for s in fam), "number of hub sets")
        at = [[s for s in fam if z in s] for z in range(v)]
        need(all(len(x) == 2 * Lx * Lx for x in at), "hub sets at a filler")
        for delta in range(Lx + 1):
            need(sum(delta in s for s in at[0]) >= Lx // 2, "near pairs")
        for _ in range(300):                                    # Lemma 4
            par, pos, mod = rng.randrange(2), 0, set()
            while True:
                pos += 2 * Lx + 5 + rng.randrange(4 * Lx)
                if pos > v - 2 * Lx - 5:
                    break
                mod.add(pos)
            S = [z for z in range(v) if (z % 2 == par) != (z in mod)]
            i = rng.randrange(len(S))
            need(frozenset((S + S)[i:i + Lx]) in fam, "Lemma 4")


def test_keep():
    """Lemma 5 by listing all results of 14 coins: intervals of length 2 or 3 on a circle of 14 points"""
    n, count = 14, 0
    for width in (2, 3):
        sets = [frozenset((i + j) % n for j in range(width)) for i in range(n)]
        nb = [sum(1 << j for j in range(n) if j != i and sets[i] & sets[j]) for i in range(n)]
        K = bin(nb[0]).count("1") + 1
        p = Q(1, 100 * K)
        x = 1 - p * (1 - 5 * K * p)
        pw = [p ** h * (1 - p) ** (n - h) for h in range(n + 1)]
        keepers = [sum(1 << i for i in range(n) if c >> i & 1 and not c & nb[i]) for c in range(1 << n)]
        for J in (range(n), range(0, n, 2), range(5), range(1)):
            mask = sum(1 << i for i in J)
            hist = [0] * (n + 1)
            for c in range(1 << n):
                if not keepers[c] & mask:
                    hist[bin(c).count("1")] += 1
            need(sum(a * b for a, b in zip(hist, pw)) <= x ** len(J), "Lemma 5")
            count += 1
    return count


def test_layout():
    """Positions, partners and colours of Sections 4 and 5 for a small invented block, two full templates"""
    Lx, H0 = 4, 14
    lines = {0: [(7, True), (8, False), (7, False)], 1: [(8, True), (7, False)]}   # (size, extra line?)
    gplaces = (5, 4, 6)
    nl = 2 * 3 + 5
    P0 = next(n for n in range(2 * Lx * nl + 1, 10 ** 4) if is_prime(n))
    q = 6007
    need(is_prime(q), "q")
    half = Lx * (q - 1) + 1
    Yof = lambda l, r: r + 4 * Lx * ((r * r + 4 * Lx * l * r) % P0)
    badD = {x * pow(Lx + 3, -1, q) % q for x in (Lx - 1, 1 - Lx)}
    usable = [l for l in range(nl) if not any((Yof(l, a) - Yof(l, b)) % q in badD
                                              for a in range(1, 2 * Lx + 1) for b in range(1, a))]
    need(len(usable) >= nl - 4, "at most four numbers are skipped")
    diffs = [Yof(l, a) - Yof(l, b) for l in range(nl) for a in range(1, 2 * Lx + 1)
             for b in range(1, 2 * Lx + 1) if a != b]
    need(len(set(diffs)) == len(diffs) and 0 not in diffs, "Lemma 3 (i)")
    numbers, templates, start = [], [], 0
    for tau in range(2):
        # the lines of one parity get consecutive usable numbers
        it = {par: usable[tau * len(lines[par]):] for par in (0, 1)}
        Y = {par: [[Yof(l, r) for r in range(1, n + 1)] for (n, _), l in zip(lines[par], it[par])] for par in (0, 1)}
        ev = {y for l in Y[0] for y in l}
        od = {y for l in Y[1] for y in l}
        sigma = next(s for s in range(10 ** 6) if not any(y + s in ev for y in od))
        places, top = [], max(max(ev), max(od) + sigma) + 1
        roles = {}
        for par in (0, 1):
            for n, l in enumerate(Y[par]):
                pos = [H0 * (y + par * sigma) + par for y in l]
                places.append(("line", pos))
                if lines[par][n][1]:
                    roles["x", par, n] = pos
        for f, n in enumerate(gplaces):
            roles["F", f] = [H0 * (top + i) + (i % 2) for i in range(n)]
            top += n
        every = sorted(p for _, l in places for p in l) + sorted(p for k, l in roles.items() if k[0] == "F" for p in l)
        every.sort()
        need(all(b - a >= 2 * Lx + 5 for a, b in zip(every, every[1:])) and every[-1] <= half - 2, "Lemma 3 (ii)")
        col = {}
        for k in sorted(roles, key=lambda k: k[0] != "F"):
            hats = [p // 2 for p in roles[k]]
            if k[0] == "F":
                col[k] = start + hats[-1]
                start += (Lx + 3) * len(hats)
            else:
                col[k] = next(c for c in range(q) if c not in {x % q for x in col.values()} and
                              not any((c - h - x) % q in (0, Lx - 1, q - Lx + 1) for h in hats for x in numbers))
            numbers += [(col[k] - h) % q for h in hats]
        need(len({c % q for c in col.values()}) == len(col), "colours of one block differ")
        templates.append((places, roles, col))
    got = [set() for _ in range(2 * half)]
    for places, roles, col in templates:
        for k, pos in roles.items():
            for p in pos:
                for a in range(half):
                    z, c = (p + 2 * a) % (2 * half), (col[k] + a) % q
                    need(c not in got[z], "a filler gets a colour twice")
                    got[z].add(c)
    for par in (0, 1):
        fw = sorted(b - a for places, _, _ in templates for _, l in places if l[0] % 2 == par
                    for a in l for b in l if b > a)
        need(len(fw) == 2 * sum(n * (n - 1) // 2 for n, _ in lines[par]), "number of partners")
        need(fw[0] >= H0 and all(b - a >= H0 for a, b in zip(fw, fw[1:])), "partners are far apart")


# ---------------------------------------------------------------- Part 6
def rejected(f, *args):
    try:
        f(*args)
    except Bad:
        return True
    return False


def full(rows, r, quads, free):
    B = check_block(rows, r, quads, free)
    check_templates(rows, r, B, TEMPLATES)
    return B


def damage(rows, r, B, rng):
    n = 0
    for y in rows:
        for part, alphabet in ((0, "PAt*"), (1, "#0-")):
            for j in range(C):
                for ch in alphabet:
                    if ch != rows[y][part][j]:
                        new = list(rows[y])
                        new[part] = new[part][:j] + ch + new[part][j + 1:]
                        bad = {y: tuple(new)}                 # the changed card first: found sooner
                        bad.update((z, rows[z]) for z in rows if z != y)
                        need(rejected(check_table, bad, QUADS), "changed letter accepted: %s %d %s" % (y, j, ch))
                        n += 1
    for which in (0, 1):
        for i in range(4):
            for x in range(2 * C):
                if x != QUADS[which][i]:
                    qq = [list(s) for s in QUADS]
                    qq[which][i] = x
                    need(rejected(check_table, rows, qq), "changed quad accepted")
                    n += 1
    for y in rows:
        for step in (1, -1):
            bad = dict(r)
            bad[y] += step
            need(rejected(full, rows, bad, QUADS, FREE), "changed r accepted")
            n += 1
    for j in range(C):
        for step in (1, -1):
            bad = list(FREE)
            bad[j] += step
            need(rejected(full, rows, r, QUADS, tuple(bad)), "changed number of free lines accepted")
            n += 1
    for i in range(6):
        for step in (1, -1):
            bad = list(TEMPLATES[0])
            bad[i] += step
            need(rejected(check_templates, rows, r, B, (tuple(bad), TEMPLATES[1])), "changed template accepted")
            n += 1
    for q in (Q0 // 2, Q0 * 3 // 4):
        need(rejected(check_conditions, q, B), "too small q accepted")
        n += 1
    return n


def main():
    rng = random.Random(1)
    rows, r = parse(TABLE)
    check_table(rows, QUADS)
    print("Part 1  table: 36 cards, all 630 pairs meet, each at exactly one label")
    B = check_block(rows, r, QUADS, FREE)
    need(B["surplus"] == Q(2417, 4048) and B["E"] == Q(1496205, 253) and B["lines"] == 3026
         and B["K0"] == 46134464 and sum(B["g"]) == Q(1369705, 253), "the numbers printed in the text")
    print("Part 2  block: %d lines, E = %s, K0 = %d, sum of g = %s, surplus = %s" % (
        B["lines"], B["E"], B["K0"], sum(B["g"]), B["surplus"]))
    T = check_templates(rows, r, B, TEMPLATES)
    for x in T:
        print("Part 3  template: lines %s, labelled places %s, s = %s" % (x["lines"], x["lab"], x["s"]))
    need(is_prime(L + 3) and L % (2 * N) == 0 and L >= 2 * M + 1, "L")
    out, num = check_conditions(Q0, B)
    print("Part 4  q0 = %d, lambda = %.12f, s = %d, G = %d, H < %.5f" % (
        Q0, num["lam"], num["s"], num["G"], float(num["H"]) + 1e-5))
    print("        left side / right side: " + " ".join("%s %.2g" % (a, float(b)) for a, b in out))
    for e in (2, 10, 10 ** 3, 10 ** 9, 10 ** 40):
        check_conditions(Q0 * e, B)
    need(k_bound(Q0, num["G"]) == K_ZERO, "k0")
    need(12 * (num["G"] + 1) * 23 * L + 23 <= Q0 and K_ZERO < 43 * 10 ** 28, "k0 is large enough")
    print("        k0 = 12 (G+1) v/2 + 2 q0 = %d" % K_ZERO)
    test_hubs(rng)
    n = test_keep()
    test_layout()
    print("Part 5  tests: hub sets, Lemma 4, Lemma 5 (%d exact cases), a small layout" % n)
    print("Part 6  %d damaged inputs, all rejected" % damage(rows, r, B, rng))
    print("ALL CHECKS HOLD")


if __name__ == "__main__":
    try:
        main()
    except Bad as err:
        print("FAILED:", err)
        sys.exit(1)
