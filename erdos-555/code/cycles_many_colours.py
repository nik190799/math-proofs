#!/usr/bin/env python3
"""Exact checks for the page ../proof-cycles-many-colours.md and its second part
../proof-cycles-many-colours-2.md (together "the text").

Run:  python3 cycles_many_colours.py

Part 1  the printed table with 12 main colours has the properties (B1) to (B4)
Part 2  tables built by the rule of Section 9 have them too (c = 6 to 262)
Part 3  the numbers of Section 4: no negative weight, free lines are full,
        the sum in Lemma 3 (ii) agrees with its formula, and (8) holds
Part 4  two blocks written out label by label: loads, pairs of main cards,
        weight of the fillers that a main card does not meet (Lemma 3 (i))
Part 5  random tests of Lemma 4 and of Step 1 in the proof of Lemma 7
Part 6  damaged input must be rejected

Parts 2, 4 and 5 are tests; the text proves the general statements by hand.
Everything is done with integers and fractions.  Standard library only.
The exit status is 0 only if every check holds.
"""
import random
import sys
from fractions import Fraction as Q
from itertools import combinations

# One row for each card: main colours 0..11, then the labels F_0..F_11.
# Main colours: * own colour (value 1), P or A value 0 at that label, t third.
# Labels F: # value 1, 0 value 0, - not used.
TABLE12 = """
U0  *PPPAPAAAAtt 000---------
U1  t*PPPAPAAAPA -000--------
U2  At*PPPAPAAPA --000-------
U3  AAt*PPPPAAAP ---000------
U4  PAAt*PPPPPAA ----000-----
U5  APAAt*tPAAAA -----000----
U6  PAPAAP*ttPPA ------0000--
U7  PPAAAAP*tPAA -------000--
U8  PPPPAPPP*ttA --------000-
U9  PPPPAPAAP*PP ---------000
U10 PAAPPPAPPt*t 0---------00
U11 PPPAPPPPPAP* 00---------0
X0  *PAAPAPPPPtt #----------0
X1  *tttPtPPPPPA -#-00-0-----
X2  t*PAAPAPPPtt 0#----------
X3  A*tttPtPPPAP --#-00-0----
X4  tt*PAAPAPPAP -0#---------
X5  PA*tttPAPPAP ---#-00-----
X6  Ptt*PAAAPPPt --0#-------0
X7  PPA*ttttPPPA ----#-000---
X8  tPtt*PAAAAPP 0--0#-------
X9  APPA*tttttPP -----#-000--
X10 PtPtt*PAPPPP -0--0#------
X11 PAPPA*ttPPPP ------#-----
X12 tPtPtt*PPAtP --0--0#-----
X13 APAPPA*tPAAP -------#----
X14 ttPPPtt*PAPP 00----0#----
X15 AAPPPPA*ttPP --------#---
X16 ttttPAtt*PPP -000---0#--0
X17 AAAAPAAA*tPP ---------#-0
X18 AAAAPAttt*PA --------0#--
X19 AAAAPtPPA*tt -----0----#-
X20 PPPAAAPAtt*P -0-------0#-
X21 PPPtttPAPA*t -0--000----#
X22 PAAPAAAAttt* ----------0#
X23 tttPttAtAPA* #-00-0------
"""
CLIQUES12 = [[11, 15, 19, 23], [0, 12, 16, 20]]


# Nine subsets of Z_131 for the largest test in Part 2.
SETS131 = [
    [6, 34, 50, 66, 68, 75, 80, 95, 116],
    [36, 41, 55, 76, 92, 118, 124, 126, 128],
    [18, 44, 48, 49, 50, 108],
    [4, 51, 53, 55, 84, 123],
    [14, 27, 56, 68, 124],
    [29, 46, 74, 103],
    [6, 52, 58, 84],
    [19, 88, 121],
    [32, 73, 112],
]


class Failure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Failure(message)


# ---------------------------------------------------------------- tables
def parse(text, cliques):
    rows = {}
    for line in text.split("\n"):
        if line.strip():
            name, main, labels = line.split()
            require((name[0], int(name[1:])) not in rows, "double row")
            rows[name[0], int(name[1:])] = (main, labels)
    return rows, cliques


def own(card):
    return card[1] if card[0] == "U" else card[1] // 2


def check_table(rows, cliques):
    """(B1) to (B4) of the text, read from the rows.  Returns the data."""
    c = len(rows) // 3
    names = [("U", i) for i in range(c)] + [("X", x) for x in range(2 * c)]
    require(c > 0 and sorted(rows) == sorted(names), "wrong set of rows")
    for y in names:
        main, labels = rows[y]
        require(len(main) == c == len(labels), "row length")
        require(set(main) <= set("PAt*") and set(labels) <= set("#0-"),
                "unknown letter")
        require([j for j in range(c) if main[j] == "*"] == [own(y)],
                "own colour")
        home = [] if y[0] == "U" else [((y[1] + 1) // 2) % c]
        require([f for f in range(c) if labels[f] == "#"] == home, "own F")
    for clique in cliques:
        require(len(set(clique)) == len(clique) >= 2
                and all(0 <= x < 2 * c for x in clique), "clique")
    # (B1): collect the cards with value 1 and with value 0 at every label
    met = {y: {} for y in names}

    def meet(y, z):
        if y != z:
            met[y][z] = met[y].get(z, 0) + 1

    def label(ones, zeros):
        for y in ones:
            for z in ones:
                meet(y, z)
            for z in zeros:
                meet(y, z)
                meet(z, y)

    for j in range(c):
        for letter, kind in (("P", "U"), ("A", "X")):
            label([y for y in names if y[0] == kind and own(y) == j],
                  [y for y in names if rows[y][0][j] == letter])
        label([y for y in names if rows[y][1][j] == "#"],
              [y for y in names if rows[y][1][j] == "0"])
    for clique in cliques:
        label([("X", x) for x in clique], [])
    require(all(len(met[y]) == 3 * c - 1 for y in names),
            "(B1): two cards do not meet")
    exact = all(set(met[y].values()) == {1} for y in names)
    # (B2)
    sizes = {x: sorted(len(k) for k in cliques if x in k)
             for x in range(2 * c)}
    require(all(sizes[2 * i + 1] == sizes[(2 * i + 2) % (2 * c)]
                for i in range(c)), "(B2)")
    # (B3)
    parity = {sum(rows["X", x][0][j] == "t" for x in range(2 * c)) % 2
              for j in range(c)}
    require(len(parity) == 1, "(B3)")
    # (B4)
    t = {y: rows[y][0].count("t") for y in names}
    phi = {y: c - rows[y][1].count("-") for y in names}
    weight = {y: Q(1) if y[0] == "U" else Q(1, 2) for y in names}
    require(sum(weight[y] * (phi[y] - t[y]) for y in names) == Q(3 * c, 2),
            "(B4)")
    square = sum(len(k) ** 2 for k in cliques)
    return dict(c=c, names=names, rows=rows, cliques=cliques, sizes=sizes,
                parity=parity.pop(), t=t, phi=phi, w=weight, square=square,
                sup=Q(1, 2) - Q(square, 8 * c), exact=exact)


def rule_table(c, cliques):
    """The table of Section 9.  The midpoints are not checked here, so that
    the test with a damaged family reaches check_table."""
    n = 2 * c
    hole = {}                          # midpoint modulo 2c -> distance
    for clique in cliques:
        for a, b in combinations(clique, 2):
            delta = (b - a) % n
            if delta > c:
                a, delta = b, n - delta
            require(delta % 2 == 0, "odd distance in a clique")
            hole[(a + delta // 2) % n] = delta
    main = {x: ["t"] * c for x in range(n)}
    labels = {x: ["-"] * c for x in range(n)}
    for x in range(n):
        main[x][x // 2] = "*"
        labels[x][((x + 1) // 2) % c] = "#"

    def zero(x, y):                    # X_x gets value 0 at the label {y,y+1}
        y %= n
        x %= n
        if y % 2 == 0:
            require(main[x][y // 2] == "t", "place used twice")
            main[x][y // 2] = "A"
        else:
            require(labels[x][((y + 1) // 2) % c] == "-", "place used twice")
            labels[x][((y + 1) // 2) % c] = "0"

    for delta in range(2, c, 2):
        for x in range(n):
            if hole.get((x + delta // 2) % n, c + 1) <= delta:
                zero(x + delta + 1, x - 1)
            else:
                zero(x, x + delta)
    rows = {("X", x): ("".join(main[x]), "".join(labels[x]))
            for x in range(n)}
    for i in range(c):
        row = ["*" if i == j else "P" if i < j else "t" for j in range(c)]
        rows["U", i] = ("".join(row), "0" * c)
    return rows, cliques


def family(C, sizes, rng, given=()):
    """Subsets of Z_C whose pair sums a+b (a, b different) cover Z_C once."""
    need = set(range(C))
    out = [list(p) for p in given]
    need -= {(a + b) % C for p in out for a, b in combinations(p, 2)}
    for m in sizes:
        misses = 0
        while misses < 40:
            start = rng.randrange(C)
            part, sums = [start], set()
            order = list(range(C))
            rng.shuffle(order)
            for z in order:
                new = {(z + a) % C for a in part}
                if (z not in part and len(new) == len(part)
                        and new <= need - sums):
                    part.append(z)
                    sums |= new
                if len(part) == m:
                    break
            if len(part) == m:
                out.append(part)
                need -= sums
            else:
                misses += 1
    for s in sorted(need):
        a = next(a for a in range(C) if 2 * a % C != s)
        out.append([a, (s - a) % C])
    sums = sorted((a + b) % C for p in out for a, b in combinations(p, 2))
    require(sums == list(range(C)), "the sums do not cover Z_C once")
    return out


def lift(C, parts):
    return ([[4 * a for a in p] for p in parts]
            + [[(4 * a - 1) % (4 * C) for a in p] for p in parts])


# ------------------------------------------------------- numbers of Section 4
def prime(n):
    return n > 1 and all(n % z for z in range(2, int(n ** .5) + 2) if z < n)


def numbers(D, N, d):
    """All weights of Section 4.2 as exact fractions."""
    c, rows, w, t, phi = D["c"], D["rows"], D["w"], D["t"], D["phi"]
    names, cliques = D["names"], D["cliques"]
    require(prime(N) and N >= max(len(k) for k in cliques), "N")
    kappa = {y: 0 if y[0] == "U" else len(D["sizes"][y[1]]) for y in names}
    sigma = {y: 0 if y[0] == "U" else sum(D["sizes"][y[1]]) for y in names}
    lam = {y: -N * kappa[y] + Q(sigma[y], 2) for y in names}
    thirdU = [sum(rows["U", i][0][j] == "t" for i in range(c))
              for j in range(c)]
    thirdX = [sum(rows["X", x][0][j] == "t" for x in range(2 * c))
              for j in range(c)]
    pi = D["parity"]
    eps = [(thirdU[j] + (thirdX[j] - pi) // 2) % 2 for j in range(c)]
    r = {y: 2 * c + phi[y] - 2 * t[y] for y in names}
    for j in range(c):
        r["U", j] += eps[j]
    theta = 3 * c + 1
    require(all(r[y] >= 0 and t[y] + r[y] <= theta for y in names), "theta")
    line = {y: 2 - w[y] / N for y in names}
    mainU = [thirdU[j] * N * line["U", 0] for j in range(c)]
    mainX = [thirdX[j] * N * line["X", 0] for j in range(c)]
    corr = {y: (t[y] + r[y]) * w[y] / N for y in names}
    need = {y: phi[y] - 2 * t[y] - r[y] - N * kappa[y] + Q(sigma[y], 2)
            + corr[y] for y in names}
    b = [4 * c * N - need["U", j] for j in range(c)]
    big = max([2 * mainU[j] + 2 * b[j] for j in range(c)]
              + [2 - 2 * lam[y] + 4 * c for y in names] + [8 * c])
    u = 2 * (int(big) // 2 + 1) - Q(pi, 2)
    g0 = u - 2 + d - 4 * c + Q(2 * theta, N)
    T = [u + eps[j] for j in range(c)]
    G = [g0 + lam["X", 2 * j] for j in range(c)]
    a = [T[j] - b[j] for j in range(c)]
    free = [T[j] - mainU[j] - mainX[j] for j in range(c)]
    require(all(a[j] >= mainU[j] and b[j] >= mainX[j] and G[j] >= 0
                for j in range(c)), "negative weight")
    require(all(x >= 0 and x % 2 == 0 for x in free), "free lines")
    extra = {y: r[y] * N * line[y] for y in names}
    point = {k: 2 - Q(len(cliques[k]), 2 * N) for k in range(len(cliques))}
    return dict(N=N, d=d, kappa=kappa, sigma=sigma, r=r, line=line,
                need=need, a=a, b=b, T=T, G=G, free=free, extra=extra,
                point=point, mainU=mainU, mainX=mainX, theta=theta,
                thirdU=thirdU, thirdX=thirdX)


def surplus(D, V):
    """Lemma 3 (ii): the sum of rho^2 over the lines minus twice the weight
    of the fillers with an exceptional label; also the sum of rho."""
    N = V["N"]
    lines = [(V["line"][y], N * (D["t"][y] + V["r"][y])) for y in D["names"]]
    lines += [(x, N * N) for x in V["point"].values()]
    lines += [(Q(2), x / 2) for x in V["free"]]
    exceptional = (sum(V["G"]) + sum(V["extra"].values())
                   + sum(N * N * x for x in V["point"].values()))
    cap = sum(x * x * n for x, n in lines) - 2 * exceptional
    c, d = D["c"], V["d"]
    limit = c - 2 * c * d - Q(D["square"], 4)
    squares = sum((D["t"][y] + V["r"][y]) * D["w"][y] ** 2
                  for y in D["names"]) / N
    require(cap == limit - Q(4 * c * V["theta"], N) + squares,
            "formula for the surplus")
    return cap, limit, sum(x * n for x, n in lines)


def states(D, V):
    """(weight, letters in the main colours, F label or None, line or None)"""
    c, N, rows = D["c"], V["N"], D["rows"]
    out = []

    def all_but(letter, j):
        return letter * j + "h" + letter * (c - 1 - j)

    for j in range(c):
        out.append((V["a"][j] - V["mainU"][j], all_but("A", j), None, None))
        out.append((V["b"][j] - V["mainX"][j], all_but("P", j), None, None))
        out.append((V["G"][j], "P" * c, j, None))
        for y in D["names"]:
            if rows[y][0][j] == "t":
                for m in range(N):
                    letter = "A" if y[0] == "U" else "P"
                    out.append((V["line"][y], all_but(letter, j), None,
                                ("third", y, j, m)))
    for y in D["names"]:
        for h in range(V["r"][y]):
            for m in range(N):
                out.append((V["line"][y], ("A" if y[0] == "U" else "P") * c,
                            None, ("extra", y, h, m)))
    for k, rho in V["point"].items():
        for x in range(N):
            for z in range(N):
                out.append((rho, "P" * c, None, ("point", k, x, z)))
    return out


def copy_labels(D, V, y, m, block):
    """All labels of copy m of card y that are not hubs: colour -> label."""
    c, N = D["c"], V["N"]
    main, labels = D["rows"][y]
    out = {}
    for j in range(c):
        if main[j] == "*":
            out["main", block, j] = ("P" if y[0] == "U" else "A", 2)
        elif main[j] == "t":
            out["main", block, j] = (("third", y, j, m), 1)
        else:
            out["main", block, j] = (main[j], 0)
        if labels[j] != "-":
            out["F", block, j] = ("F", 2 if labels[j] == "#" else 0)
    for h in range(V["r"][y]):
        out["extra", block, y, h] = (("extra", y, h, m), 1)
    for k, clique in enumerate(D["cliques"]):
        if y[0] == "X" and y[1] in clique:
            a = clique.index(y[1])
            for x in range(N):
                out["clique", block, k, x] = (
                    ("point", k, x, (a * x + m) % N), 1)
    return out


def check_blocks(D, N, d):
    """Two blocks by the definition.  Values are doubled: 2, 1, 0."""
    c = D["c"]
    V = numbers(D, N, d)
    special = states(D, V)
    S = sum(s[0] for s in special)
    minus_const = (-2 + d + 4 * c * N - sum(V["b"]) - sum(V["G"])
                   - sum(V["extra"]["X", x] for x in range(2 * c))
                   - sum(N * N * x for x in V["point"].values()))
    q = int(4 * S) + 10                # number of exceptional colours
    total = 2 * q - 2 + d
    minus = q + minus_const
    plus = total - minus - S
    both = max(Q(0), minus + S - plus)
    require(min(plus, minus, minus - both, plus - S - minus + both) >= 0,
            "plus and minus")
    fillers = []
    for w, letters, f, line in special:
        fillers.append((w, [(letters, f, line), ("A" * c, None, None)]))
        fillers.append((w, [("A" * c, None, None), (letters, f, line)]))
    for w, s, z in ((both, "P", "P"), (minus - both, "P", "A"),
                    (minus - both, "A", "P"),
                    (plus - S - minus + both, "A", "A")):
        fillers.append((w, [(s * c, None, None), (z * c, None, None)]))
    require(sum(w for w, _ in fillers) == total, "total weight")
    cards = []
    for w, parts in fillers:
        lab = {}
        for block, (letters, f, line) in enumerate(parts):
            for j in range(c):
                if letters[j] != "h":
                    lab["main", block, j] = (letters[j], 0)
                elif line is None:
                    lab["main", block, j] = (("free", j), 1)
                else:
                    lab["main", block, j] = (line, 1)
            if f is not None:
                lab["F", block, f] = ("F", 0)
            if line is not None and line[0] == "extra":
                lab["extra", block, line[1], line[2]] = (line, 1)
            if line is not None and line[0] == "point":
                lab["clique", block, line[1], line[2]] = (line, 1)
        cards.append((w, lab))
    mains = []
    for block in (0, 1):
        for y in D["names"]:
            for m in range(N):
                lab = copy_labels(D, V, y, m, block)
                # the other block: cells of block 0 at A, U of block 0 at P;
                # U of block 1 at A, cells of block 1 at P
                letter = "A" if (block == 0) == (y[0] == "X") else "P"
                for j in range(c):
                    lab["main", 1 - block, j] = (letter, 0)
                mains.append((D["w"][y] / N, lab, y, m))
    load = {}
    for w, lab in [x[:2] for x in mains] + cards:
        for colour, (name, value) in lab.items():
            key = (colour, name)
            load[key] = load.get(key, 0) + w * value
    for (colour, name), x in load.items():
        if name[0] == "free":          # free lines: a multiple of a full line
            require(x % 2 == 0, "free line")
        else:
            require(x <= 2, "load above 1")

    def meet(a, b):
        if len(a) > len(b):
            a, b = b, a
        for colour, (name, value) in a.items():
            other = b.get(colour)
            if (other is not None and other[0] == name
                    and value + other[1] >= 2 and name[0] != "free"):
                return True
        return False

    for a, b in combinations(mains, 2):
        require(meet(a[1], b[1]), "two main cards do not meet")
    require(all(any(v >= 1 for _, v in lab.values()) for _, lab, _, _
                in mains), "a main card does not meet itself")
    for w, lab, y, m in mains:
        missing = sum(x for x, other in cards if not meet(lab, other))
        hubs = q - sum(colour[0] != "main" for colour in lab)
        require(missing <= hubs, "too much weight is missing")
        if y[0] == "U":
            require(missing == hubs, "weight missing at U")
    return len(mains), len(cards)


# --------------------------------------------------------- tests of two lemmas
def test_tiling(rng):
    L = 3
    for _ in range(300):
        groups = [[(i, z) for z in range(rng.randrange(L, 12))]
                  for i in range(rng.randrange(1, 9))]
        while sum(map(len, groups)) % L:
            groups[-1].append((len(groups) - 1, len(groups[-1])))
        rest, sets = [], []
        for g in groups:
            rest = rest + g
            while len(rest) >= L:
                sets.append(rest[:L])
                rest = rest[L:]
        require(not rest and all(s[-1][0] - s[0][0] <= 1 for s in sets),
                "tiling")


def test_preselection(rng):
    for L in (2, 3, 4):
        M = 100 * L
        for m1, m2 in ((M, M), (M, M + 1), (M + 1, M), (M + 1, M + 1)):
            bad = (rng.randrange(m1), rng.randrange(m2))
            pick = {}
            for i in range(m1):
                row = [(i, (i + h) % M) for h in range(1, L + 2)]
                pick.update({p: "row" for p in
                             [p for p in row if p != bad][:L]})
            for j in range(m2):
                col = [((j + h) % M, j) for h in range(1, L + 2)]
                for p in [p for p in col if p != bad][:L]:
                    require(p not in pick, "pair chosen twice")
                    pick[p] = "col"
            require(len(pick) == L * (m1 + m2) and bad not in pick, "count")
            into = [0] * m2
            for (i, j), kind in pick.items():
                into[j] += kind == "row"
            require(max(into) <= 2 * L, "chosen too often")


# --------------------------------------------------------------- damaged input
def rejected(action):
    try:
        action()
    except Failure:
        return True
    return False


def damaged(D):
    rows, cliques, c = D["rows"], D["cliques"], D["c"]
    tried = 0
    for y in D["names"]:
        for part, alphabet in ((0, "PAt*"), (1, "#0-")):
            for j in range(c):
                for letter in alphabet:
                    if rows[y][part][j] == letter:
                        continue
                    new = dict(rows)
                    both = list(rows[y])
                    both[part] = (both[part][:j] + letter + both[part][j+1:])
                    new[y] = tuple(both)
                    tried += 1
                    require(rejected(lambda: check_table(new, cliques)),
                            "a damaged table was accepted: %s" % (y,))
    less = dict(rows)
    del less["U", 3]
    jobs = [lambda: check_table(less, cliques),
            lambda: check_table(rows, cliques[:1]),
            lambda: check_table(rows, [[11, 15, 19, 22], cliques[1]]),
            lambda: numbers(D, 9, Q(1, 20)),
            lambda: numbers(D, 3, Q(1, 20))]

    def wrong(change):
        V = numbers(D, 5, Q(1, 20))
        change(V)
        surplus(D, V)

    def heavier(V):
        V["line"]["U", 0] += Q(1, 5)

    def moved(V):
        V["G"][0] -= 1

    jobs += [lambda: wrong(heavier), lambda: wrong(moved)]
    # Section 9 with a family whose sums do not cover every residue once
    jobs.append(lambda: check_table(*rule_table(10, lift(5, [[0, 1, 2],
                                                             [1, 3], [2, 4]]))))
    for job in jobs:
        tried += 1
        require(rejected(job), "a damaged input was accepted")
    return tried


def main():
    rng = random.Random(5)
    D = check_table(*parse(TABLE12, CLIQUES12))
    require(D["exact"] and D["sup"] == Q(1, 6) and D["parity"] == 1,
            "table of 12 colours")
    print("1. printed table, c = 12: (B1) to (B4) hold; all",
          36 * 35 // 2, "pairs meet, each once; bound for d:", D["sup"])
    tables = [D]
    for C, sizes in ((3, [3]), (5, [3]), (7, [3]), (9, [3]), (15, [4, 3]),
                     (27, [5, 4, 3]), (63, [7, 6, 5, 4, 3]),
                     (131, [])):
        parts = family(C, sizes, rng, SETS131 if C == 131 else ())
        E = check_table(*rule_table(2 * C, lift(C, parts)))
        require(E["exact"], "a pair meets twice")
        tables.append(E)
        print("2. rule of Section 9, c = %d, largest clique %d: (B1) to (B4)"
              " hold, each pair once; bound for d: %s = %.4f"
              % (2 * C, max(map(len, parts)), E["sup"], E["sup"]))
    require(tables[1]["sup"] == Q(1, 8), "two triples")
    for E, d in ((tables[0], Q(1, 20)), (tables[0], Q(4, 25)),
                 (tables[1], Q(3, 25)), (tables[5], Q(7, 50)),
                 (tables[-1], Q(1, 5))):
        eta = E["c"] * (1 - 2 * d) - Q(E["square"], 4)
        require(eta > 0, "d is too large for this table")
        N = int(8 * E["c"] * (3 * E["c"] + 1) / eta) + 1
        while not prime(N):
            N += 1
        V = numbers(E, N, d)
        cap, limit, rho = surplus(E, V)
        require(limit == eta and cap >= eta / 2, "surplus")
        L = 2 * N * d.denominator
        L *= int(4 * rho / eta / L) + 1
        require(all((L * x).denominator == 1 for x in
                    [d] + V["a"] + V["b"] + V["G"] + V["T"]
                    + list(V["line"].values()) + list(V["point"].values())),
                "weights are not multiples of 1/L")
        require(cap - rho / L >= eta / 4 > 0, "surplus with atoms")
        print("3. c = %d, d = %s: N = %d, L = %d, surplus %.4f > 0"
              % (E["c"], d, N, L, cap - rho / L))
    for E, N, d in ((tables[1], 3, Q(1, 10)), (tables[1], 5, Q(1, 9)),
                    (tables[2], 3, Q(1, 20)), (tables[0], 5, Q(1, 20))):
        print("4. two blocks, c = %d, N = %d: loads, all pairs and missing"
              " weights right; %d main cards, %d kinds of fillers"
              % ((E["c"], N) + check_blocks(E, N, d)))
    test_tiling(rng)
    test_preselection(rng)
    print("5. random tests of Lemma 4 and of Step 1 of Lemma 7: right")
    print("6. damaged inputs, all rejected:", damaged(D))
    print("ALL CHECKS HOLD")


if __name__ == "__main__":
    try:
        main()
    except Failure as error:
        print("FAILED:", error)
        sys.exit(1)
