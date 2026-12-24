#!/usr/bin/env python3
"""Tests for "The multicolour Ramsey number of long odd cycles, with an explicit length".

Run:  python3 -I cycles_odd_exact.py        (standard library only, about 15 seconds)

These are TESTS. They are not part of the proof. They try the lemmas on very small
cubes and graphs, far below the range l >= 2^(12k+182), and they check the numerical
inequalities for finitely many k and eps.  A passed test proves nothing about the
other cases.  Lemma 2 itself needs rho <= 1/250; we test its growth step and its
path construction on small graphs with other thresholds, not the lemma as stated.
Random tests use a fixed seed.

Arithmetic: groups 1-5 and 7 use integers and fractions (exact).  Group 6 uses
400-digit decimals; every inequality must hold with a relative margin of 10^-60.

Every group also contains a planted fault: a false variant that the same check has
to reject.  Exit code 0: all checks passed and all faults were caught.  Else 1.
"""
import sys
import time
import random
from fractions import Fraction as Fr
from itertools import product, combinations
from decimal import Decimal as D, getcontext

getcontext().prec = 400
rng = random.Random(20260101)
FAILED = []
T0 = time.time()


def check(name, ok, info=""):
    print("%-6s %s %s [%.1fs]" % ("ok" if ok else "FAILED", name, info, time.time() - T0), flush=True)
    if not ok:
        FAILED.append(name)


# ---------------------------------------------------------------- words, subcubes
def words(k):
    return list(product((0, 1, 2), repeat=k))          # 2 stands for the star


def weight(t):
    return t.count(2)


def cube(t):
    return frozenset(product(*[(0, 1) if a == 2 else (a,) for a in t]))


def dist(s, t):
    """distinguishable, by the definition with coordinates"""
    return any(a + b == 1 and a != 2 and b != 2 for a, b in zip(s, t))


def Q(x, y, rel=None):
    rel = rel or (lambda s, t: not dist(s, t))
    return sum((a * b for s, a in x.items() for t, b in y.items() if rel(s, t)), Fr(0))


def H(x, rel=None):
    return sum(((weight(t) + 2) * a for t, a in x.items()), Fr(0)) - Q(x, x, rel)


# ---------------------------------------------------------------- 1. Lemma 4
def free_words(x):
    return [t for t, a in x.items() if a > 0 and not (weight(t) == 1 and a == 1)]


def compress(x):
    """full tree of the compression; returns list of (probability, terminal vector)"""
    todo, out = [(Fr(1), dict(x))], []
    while todo:
        p, y = todo.pop()
        fr = free_words(y)
        pair = next(((s, t) for s, t in combinations(fr, 2) if not dist(s, t)), None)
        if pair is None:
            out.append((p, y))
            continue
        s, t = pair
        up = min([y[t]] + ([1 - y[s]] if weight(s) == 1 else []))     # move weight t -> s
        dn = min([y[s]] + ([1 - y[t]] if weight(t) == 1 else []))     # move weight s -> t
        for q, d in ((dn / (up + dn), up), (up / (up + dn), -dn)):
            z = dict(y)
            z[s] += d
            z[t] -= d
            todo.append((p * q, {u: a for u, a in z.items() if a}))
    return out


def defect_formula(y, k):
    """right side of (6), and whether all t_sigma >= 0"""
    T = [t for t, a in y.items() if weight(t) == 1 and a == 1]
    S = free_words(y)
    pts = list(product((0, 1), repeat=k))
    covT = {c: sum(c in cube(t) for t in T) for c in pts}
    total, good = Fr(0), True
    total += sum((d - 1) ** 2 for d in covT.values() if d >= 1)
    covered = set(c for c in pts if covT[c])
    for s in S:
        d = sum(not dist(s, t) for t in T)
        U = sum(covT[c] == 0 for c in cube(s))
        ts = U - (weight(s) + 2 - 2 * d) * y[s] + y[s] ** 2
        good = good and ts >= 0
        total += ts
        covered |= cube(s)
    return total + 2 ** k - len(covered), good


def random_capped(k, W, supp):
    x = {}
    for t in rng.sample(W, supp):
        cap = 8 if weight(t) == 1 else rng.choice((4, 8, 8 * (weight(t) + 1)))
        x[t] = Fr(rng.randint(1, cap), 8)
    return x


def group1():
    ok_rel = all(dist(s, t) == (not (cube(s) & cube(t))) for k in (2, 3) for s in words(k) for t in words(k))
    check("1a distinguishable = disjoint subcubes, k=2,3", ok_rel)
    ok, n, top = True, 0, Fr(0)
    for k, reps, sizes in ((2, 400, (2, 3, 4, 5)), (3, 250, (2, 3, 4, 5, 6))):
        W = words(k)
        for _ in range(reps):
            x = random_capped(k, W, rng.choice(sizes))
            outs = compress(x)
            ok = ok and H(x) <= 2 ** k
            ok = ok and sum(p for p, _ in outs) == 1 and sum(p * H(y) for p, y in outs) == H(x)
            for t in W:
                ok = ok and sum(p * y.get(t, 0) for p, y in outs) == x.get(t, 0)
            for p, y in outs:
                val, good = defect_formula(y, k)
                ok = ok and good and val == 2 ** k - H(y) and sum(y.values()) == sum(x.values())
                ok = ok and all(a >= 0 and (weight(t) != 1 or a <= 1) for t, a in y.items())
                top = max(top, H(y) / 2 ** k)
                n += 1
    check("1b compression (5), formula (6), H <= 2^k", ok, "%d terminal vectors, largest H/2^k = %s" % (n, top))
    # all sets T of edges of the cube with random terminal S
    ok, n = True, 0
    for k in (2, 3):
        E = [t for t in words(k) if weight(t) == 1]
        W = words(k)
        for mask in range(2 ** len(E)):
            y = {t: Fr(1) for i, t in enumerate(E) if mask >> i & 1}
            for s in rng.sample(W, len(W)):
                if s not in y and all(dist(s, u) for u in free_words(y)):
                    d = sum(not dist(s, t) for t in y if weight(t) == 1 and y[t] == 1)
                    best = max(Fr(1, 8), Fr(weight(s) + 2 - 2 * d, 2))
                    y[s] = min(best, Fr(7, 8)) if weight(s) == 1 else best
            val, good = defect_formula(y, k)
            ok = ok and good and val == 2 ** k - H(y)
            n += 1
    check("1c all sets of full edges, k=2,3", ok, "%d vectors" % n)
    x = {(2, 0): Fr(3, 2), (2, 1): Fr(3, 2)}               # not capped
    check("1  planted fault (cap dropped) is caught", H(x) > 4, "H = %s > 4" % H(x))


# ---------------------------------------------------------------- 2. Lemmas 5, 6
def val(t):
    return max(1, weight(t))


def partitions(k, dims):
    W = [(t, cube(t)) for t in words(k) if weight(t) in dims]
    pts = sorted(product((0, 1), repeat=k))

    def rec(used, cur):
        c = next((c for c in pts if c not in used), None)
        if c is None:
            yield {t: Fr(val(t)) for t in cur}
            return
        for t, q in W:
            if c in q and not (q & used):
                yield from rec(used | q, cur + [t])
    return list(rec(frozenset(), []))


def diff(x, y):
    z = dict(x)
    for t, a in y.items():
        z[t] = z.get(t, Fr(0)) - a
    return {t: a for t, a in z.items() if a}


def separation(P, const, rel=None):
    worst = None
    for x, y in combinations(P, 2):
        z = diff(x, y)
        r = -Q(z, z, rel) / sum(abs(a) for a in z.values())
        worst = r if worst is None else min(worst, r)
    return worst >= const, worst


def group2():
    P = {k: partitions(k, (0, 1, 2)) for k in (2, 3)}
    for k in (2, 3):
        ok = all(H(x) == 2 ** k and sum(x.values()) == Fr(2 ** k + sum(weight(t) == 0 for t in x), 2) for x in P[k])
        check("2a H = 2^k and the norm on O', k=%d" % k, ok, "%d vectors" % len(P[k]))
        ok, worst = separation(P[k], Fr(1, 6))
        check("2b Lemma 6, k=%d, all pairs" % k, ok, "smallest ratio %s" % worst)
    P4 = partitions(4, (1, 2))
    ok = True
    for _ in range(8000):
        x, y = rng.sample(P4, 2)
        z = diff(x, y)
        ok = ok and -Q(z, z) >= sum(abs(a) for a in z.values()) / 6
    check("2b Lemma 6, k=4, 8000 random pairs from O", ok, "O has %d vectors" % len(P4))
    ok = True
    for k in (2, 3):
        W = words(k)
        pts = list(product((0, 1), repeat=k))
        for _ in range(300):
            a, b = ({t: Fr(rng.randint(-6, 6)) for t in rng.sample(W, 6)} for _ in "ab")
            na = sum(2 ** weight(t) * abs(u) for t, u in a.items())
            lb = max(sum(abs(u) for t, u in b.items() if c in cube(t)) for c in pts)
            ok = ok and abs(Q(a, b)) <= na * lb
    check("2c Lemma 5, random vectors", ok)
    ok, worst = separation(P[3], Fr(1, 2))
    check("2  planted fault (1/2 in place of 1/6) is caught", not ok)
    ok, worst = separation(P[2], Fr(1, 6), rel=lambda s, t: s == t)
    check("2  planted fault (~ replaced by equality) is caught", not ok, "ratio %s" % worst)


# ---------------------------------------------------------------- 3. the claim in (E2)
def components(size, edges):
    lab = list(range(size))
    for a, b in edges:
        if lab[a] != lab[b]:
            old = lab[b]
            lab = [lab[a] if u == old else u for u in lab]
    return lab


def claim_holds(M, pairs, js, comp):
    return any(js[a] == js[b] and comp[js[a]][a] == comp[js[a]][b] and M[a][js[a]] != M[b][js[a]] for a, b in pairs)


def flipping(k, allow_unjoined=False, samples=None):
    """All perfect matchings, one colour of Delta for each pair, all choices j_sigma; or random samples.
    One colour for each pair is the hardest case: more edges only enlarge components."""
    bad = n = 0
    Ms = [sorted(M) for M in partitions(k, (1,))]
    for M in (Ms if samples is None else [rng.choice(Ms) for _ in range(samples)]):
        pairs = list(combinations(range(len(M)), 2))
        opts = [[j for j in range(k) if {M[a][j], M[b][j]} == {0, 1}] + ([None] if allow_unjoined else [])
                for a, b in pairs]
        jopts = [[j for j in range(k) if t[j] != 2] for t in M]
        for ch in (product(*opts) if samples is None else [[rng.choice(o) for o in opts]]):
            comp = [components(len(M), [p for p, c in zip(pairs, ch) if c == j]) for j in range(k)]
            for js in (product(*jopts) if samples is None else [[rng.choice(o) for o in jopts] for _ in range(20)]):
                n += 1
                bad += not claim_holds(M, pairs, js, comp)
    return bad, n


def group3():
    for k in (2, 3):
        bad, n = flipping(k)
        check("3a claim in (E2), k=%d, exhaustive" % k, bad == 0 and n > 0, "%d cases" % n)
    bad, n = flipping(4, samples=3000)
    check("3b claim in (E2), k=4, random cases", bad == 0, "%d cases" % n)
    bad, n = flipping(3, True)
    check("3  planted fault (unjoined pairs allowed) is caught", bad > 0, "%d of %d cases fail" % (bad, n))


# ---------------------------------------------------------------- 4. Lemmas 1, 2
def popc(a):
    return bin(a).count("1")


def mixing_constant(adj, verts):
    """exact largest rho with E(X,Y) >= rho z(2h-z) on the graph induced on verts, and a worst pair.
    For given Y and |X| the best X is found by sorting."""
    h = len(verts)
    W = sum(1 << v for v in verts)
    best = None
    for ym in range(2 ** h):
        Y = sum(1 << verts[i] for i in range(h) if ym >> i & 1)
        cnt = [popc(adj[u] & Y) for u in verts]
        gain = sorted((popc(adj[u] & W) - 2 * c, u) for u, c in zip(verts, cnt))
        E, X, ny = sum(cnt), 0, popc(Y)
        for a in range(h + 1):
            if a:
                E += gain[a - 1][0]
                X |= 1 << gain[a - 1][1]
            z = a + ny
            if 0 < z < 2 * h:
                r = Fr(E, z * (2 * h - z))
                if best is None or r < best[0]:
                    best = (r, X, Y)
    return best


def is_bipartite(adj, verts):
    col = {}
    for v in verts:
        if v in col:
            continue
        col[v] = 0
        st = [v]
        while st:
            u = st.pop()
            for w in verts:
                if adj[u] >> w & 1:
                    if w not in col:
                        col[w] = 1 - col[u]
                        st.append(w)
                    elif col[w] == col[u]:
                        return False
    return True


def random_graph(n, num, den):
    adj = [0] * n
    for a, b in combinations(range(n), 2):
        if rng.randrange(den) < num:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    return adj


def cut_graph(adj, rho):
    """Lemma 1 with exact search for violating pairs; returns (deleted edges, structure ok)"""
    adj = adj[:]
    N, deleted, todo, done = len(adj), 0, [list(range(len(adj)))], []
    while todo:
        W = todo.pop()
        if is_bipartite(adj, W):
            done.append(W)
            continue
        r, X, Y = mixing_constant(adj, W)
        if r >= rho:
            done.append(W)
            continue
        for u, v in combinations(W, 2):
            if adj[u] >> v & 1:
                if ((X >> u & 1) != (Y >> v & 1)) or ((X >> v & 1) != (Y >> u & 1)):
                    adj[u] &= ~(1 << v)
                    adj[v] &= ~(1 << u)
                    deleted += 1
        parts = ([u for u in W if X & Y & 1 << u], [u for u in W if not (X | Y) & 1 << u],
                 [u for u in W if (X ^ Y) & 1 << u])
        todo += [P for P in parts if P]
    where = {u: i for i, W in enumerate(done) for u in W}
    ok = len(where) == N == sum(len(W) for W in done)
    ok = ok and all(where[u] == where[v] for u, v in combinations(range(N), 2) if adj[u] >> v & 1)
    ok = ok and all(is_bipartite(adj, W) or mixing_constant(adj, W)[0] >= rho for W in done)
    return deleted, ok


def chain(adj, a, tau, steps):
    """X_1, X_2, ... of the proof of Lemma 2 with threshold tau (in place of theta h); None if S is empty"""
    h = len(adj)
    S, T = adj[a], (1 << h) - 1
    while True:
        S2 = sum(1 << u for u in range(h) if S >> u & 1 and popc(adj[u] & T) >= tau)
        T2 = sum(1 << v for v in range(h) if T >> v & 1 and popc(adj[v] & S2) >= tau)
        if (S2, T2) == (S, T):
            break
        S, T = S2, T2
    if not S:
        return None
    Xs = [S]
    for _ in range(steps):
        Xs.append(sum(1 << v for v in range(h) if popc(adj[v] & Xs[-1]) >= tau))
    return Xs


def growth_ok(adj, rho, tau):
    """monotone chain; and rho z(2h-z) <= tau(2h-z) + h|X_{i+2} minus X_i|, which is the step before (3)"""
    h, n = len(adj), 0
    for a in range(h):
        Xs = chain(adj, a, tau, 8)
        if Xs is None:
            continue
        for i in range(len(Xs) - 2):
            if Xs[i] & ~Xs[i + 2]:
                return False, n
            z = popc(Xs[i]) + popc(Xs[i + 1])
            if rho * z * (2 * h - z) > tau * (2 * h - z) + h * popc(Xs[i + 2] & ~Xs[i]):
                return False, n
            n += rho * z > tau                         # count only the steps with content
    return True, n


def exact_paths(adj, s, r, tau):
    """steps (iii), (iv) of the proof of Lemma 2 for path length s; True if all paths were found"""
    h = len(adj)
    ch = [chain(adj, a, tau, s) for a in range(h)]
    if any(c is None or c[s - 1] != (1 << h) - 1 for c in ch):
        return False
    for _ in range(200):
        perm = rng.sample(range(h), r * (s - 1))
        R = [sum(1 << v for v in perm[i * r:(i + 1) * r]) for i in range(s - 1)]
        if all(adj[v] & ch[a][i] & R[i] for a in range(h) for i in range(s - 1) for v in range(h) if ch[a][i + 1] >> v & 1):
            break
    else:
        return False
    U = sum(R)
    out = [v for v in range(h) if not U >> v & 1]
    for a in out:
        for b in out:
            if a == b:
                continue
            path = [b]
            for i in range(s - 2, -1, -1):
                c = adj[path[-1]] & ch[a][i] & R[i]
                if not c:
                    return False
                path.append((c & -c).bit_length() - 1)
            path.append(a)
            if len(set(path)) != s + 1 or not all(adj[u] >> v & 1 for u, v in zip(path, path[1:])):
                return False
    return True


def group4():
    total = 0
    good = True
    for _ in range(60):
        N = rng.choice((6, 7, 8))
        adj = random_graph(N, rng.choice((3, 4, 5, 6)), 10)
        rho = Fr(rng.choice((1, 2, 3, 4)), 20)
        d, st = cut_graph(adj, rho)
        good = good and st and d <= 2 * rho * N * N
        total += d
    check("4a Lemma 1 on graphs with 6-8 points", good, "%d edges deleted in all" % total)
    good, n = True, 0
    for h in (7, 8, 9, 10):
        for _ in range(8):
            adj = random_graph(h, rng.choice((5, 6, 7, 8)), 10)
            rho = mixing_constant(adj, list(range(h)))[0]
            if rho > 0:
                for tau in (1, 2):
                    g, c = growth_ok(adj, rho, tau)
                    good, n = good and g, n + c
    check("4b growth step on mixing graphs", good and n > 100, "%d steps with rho z > tau" % n)
    adj = random_graph(60, 7, 10)
    check("4c paths with exactly s edges, s=3,4,5", all(exact_paths(adj, s, 12, 8) for s in (3, 4, 5)))
    two = [0b1111 & ~(1 << u) if u < 4 else 0b11110000 & ~(1 << u) for u in range(8)]     # 2 copies of K_4
    check("4  planted fault (2 K_4 called 1/5-mixing) is caught", not growth_ok(two, Fr(1, 5), 1)[0])
    bip = [((1 << 60) - (1 << 30)) if u < 30 else (1 << 30) - 1 for u in range(60)]       # K_{30,30}
    check("4  planted fault (bipartite graph in step (iv)) is caught", not exact_paths(bip, 4, 12, 8))
    k6 = [0b111111 & ~(1 << u) for u in range(6)]
    d, _ = cut_graph([a if u < 6 else 0 for u, a in enumerate(k6 + [0, 0])], Fr(1, 2))
    check("4  planted fault (deletion bound rho N^2/20) is caught", d > Fr(1, 2) * 64 / 20, "%d edges" % d)


# ---------------------------------------------------------------- 5. lower bound colouring
def lower_colouring(k, l):
    n = 2 ** k * l
    col = {}
    for a, b in combinations(range(n), 2):
        x, y = a // (2 * l), b // (2 * l)
        col[a, b] = (x ^ y).bit_length()               # 0 inside a K_{2l}, else the highest differing bit
    return n, col


def has_cycle(adj, n, L):
    """exact search for a cycle with L edges; its smallest point is the start"""
    def rec(start, u, left, used):
        if left == 0:
            return bool(adj[u] >> start & 1)
        c = adj[u] & ~used & ~((1 << start + 1) - 1)
        while c:
            b = c & -c
            c ^= b
            if rec(start, b.bit_length() - 1, left - 1, used | b):
                return True
        return False
    return any(rec(s, s, L - 1, 1 << s) for s in range(n))


def mono_cycle(n, col, k, L):
    for c in range(k):
        adj = [0] * n
        for (a, b), d in col.items():
            if d == c:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        if has_cycle(adj, n, L):
            return True
    return False


def group5():
    for k, l in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)):
        n, col = lower_colouring(k, l)
        check("5  no C_%d in one colour, k=%d, %d points" % (2 * l + 1, k, n),
              n == 2 ** k * l and len(set(col.values())) == k and not mono_cycle(n, col, k, 2 * l + 1))
    n, col = lower_colouring(2, 2)
    for a in range(n):                                  # a new point, treated like point 0
        col[a, n] = col[min(0, a), max(0, a)] if a else 0
    check("5  planted fault (one more point in a K_{2l}) is caught", mono_cycle(n + 1, col, 2, 5))


# ---------------------------------------------------------------- 6. numerical inequalities
LN2 = D(2).ln()
TOL = D(10) ** -60


def lt(a, b):
    """a < b with a safe margin; a, b > 0"""
    return a * (1 + TOL) < b


def exact_sizes(k, expo):
    """list of (name, holds) for the inequalities of Section 7 at l = 2^expo"""
    kk = D(k)
    l = D(2) ** expo
    N = D(2) ** k * l + 1
    rho = D(2) ** (-3 * k - 38) / kk ** 2
    eta = D(2) ** (-k - 34) / kk
    Lam = -rho.ln()
    s = 5 * Lam / rho                                   # upper bound for the integer s
    g = 20 * Lam / rho ** 3 * (2 * N.ln() + s.ln())
    M_hi, M_lo = N / (2 * l), D(2) ** (k - 1) * l / (l + g)
    b1 = 4 * kk * rho * M_hi ** 2 + M_hi / (2 * l)
    Del = 2 * kk * rho * N ** 2
    e0 = 2 ** D(k) * eta
    return [
        ("rho <= 1/250", lt(rho, D(1) / 250)),
        ("2l >= s", lt(s, 2 * l)),
        ("ln s <= 2 Lam", lt(s.ln(), 2 * Lam)),
        ("g <= 2^(-2k-35) l/k", lt(g, D(2) ** (-2 * k - 35) * l / kk)),
        ("beta' < eta/8", lt(b1, eta / 8)),
        ("2^k - H(y) <= eta", lt(2 ** D(k) - 2 * M_lo + 4 * b1, eta)),
        ("2m <= 2.001 l", lt(2 * (l + g), D("2.001") * l)),
        ("|Del|", lt(Del, D(2) ** (-k - 36) * l * l / kk)),
        ("Bad", lt(2000 * Del / l, l / 10 ** 6)),
        ("R*", lt(kk * 2 ** D(k - 1) * g, l / 10 ** 6)),
        ("matchings removed", lt(kk * D(4) ** k * D(2) ** (k + 3), l / 10 ** 6)),
        ("2^(k+2) <= l/100", lt(D(2) ** (k + 2), l / 100)),
        ("3t+3 <= 2l", lt(3 * D(2) ** (k - 1) + 3, 2 * l)),
        ("Lemma 7, last line", lt(D("433.1") * e0.sqrt() + (D("228.1") * k + 1682) * e0, D("0.003"))),
    ]


def T(k):
    Lam = (3 * k + 38) * LN2 + 2 * D(k).ln()
    return 20 * D(k) ** 7 * Lam * (2 * (13 * k + 183) * LN2 + 2 * Lam)


def asym_sizes(k, eps, const):
    """inequalities of Section 5 at l = the smallest integer >= L"""
    rho = eps / (33 * k * D(2) ** k)
    Lam = -rho.ln()
    L = const * Lam ** 2 / (eps * rho ** 3)
    l = L.to_integral_value(rounding="ROUND_CEILING")
    s = (5 * Lam / rho).to_integral_value(rounding="ROUND_FLOOR")
    N = ((1 + eps) * D(2) ** k * l).to_integral_value(rounding="ROUND_FLOOR")
    r = (4 / rho ** 2 * (N * N * s).ln()).to_integral_value(rounding="ROUND_CEILING")
    g = (s - 1) * r
    M = N / (2 * l)
    b1 = 4 * k * rho * M ** 2 + M / (2 * l)
    B = 80 * Lam / (eps * rho ** 3)
    return [
        ("rho", lt(rho, D(1) / 250)),
        ("(2)", lt(g, 20 * Lam / rho ** 3 * (N * N * s).ln())),
        ("(7)", lt(B * (2 * L.ln() + (D(4) ** (k + 1) * s).ln()), L)),
        ("g <= eps l/4", lt(g, eps * l / 4)),
        ("beta'", lt(b1, eps * D(2) ** k / 8)),
        ("final", lt(2 * (l + g) * (D(2) ** (k - 1) + 2 * b1), N)),
        ("min l_i allowed", lt(5 * Lam / (2 * rho), L)),
    ]


def group6():
    bad = [(k, n) for k in range(2, 401) for n, v in exact_sizes(k, 12 * k + 182) if not v]
    check("6a all sizes in Section 7, 2 <= k <= 400", not bad, str(bad[:3]) if bad else "")
    table = {2: "24.8", 3: "29.1", 4: "32.2", 5: "34.7", 6: "36.7", 7: "38.4", 8: "39.9", 9: "41.2",
             10: "42.4", 11: "43.5", 12: "44.5", 13: "45.4"}
    ok = all(lt(T(k).ln() / LN2, D(v)) and D(v) < k + 33 for k, v in table.items())
    check("6b table for T(k)", ok)
    ok = Fr(14, 13) ** 9 < Fr(195, 100) and all(lt(T(k + 1), 2 * T(k)) for k in range(13, 2000))
    check("6c T(k+1) < 2T(k), 13 <= k < 2000", ok)
    ok = True
    for h in range(3, 8):                               # list of cases in Lemma 4
        ok = ok and 2 ** h - (Fr(h, 2) + 1) ** 2 >= Fr(7, 4) and 2 ** h - 2 - Fr(h * h, 4) >= 3 and 2 ** h - h - 2 >= 3
    u = Fr(3977, 1000)
    ok = ok and u * (u / 2 - 1) - Fr(3, 1000) > Fr(392, 100) > Fr(354, 100) >= Fr(403, 100) - Fr(1, 2)
    ok = ok and 6 * Fr(18001, 1000) * 4 + 1 <= Fr(4331, 10) and Fr(108006, 1000) * 2 + 12 <= Fr(2281, 10)
    ok = ok and Fr(108006, 1000) * 15 + 60 + Fr(17, 10) <= 1682
    check("6d constants in Lemmas 4 and 7 and in (P1)", ok)
    epss = [D(1), D("0.5"), D("0.1"), D("0.001"), D(10) ** -9]
    bad = [(k, str(e), n) for k in list(range(2, 41)) + [100] for e in epss
           for n, v in asym_sizes(k, e, 1100) if not v]
    check("6e all sizes in Section 5", not bad, str(bad[:3]) if bad else "")
    n1 = [n for n, v in exact_sizes(10, 12 * 10 + 170) if not v]
    check("6  planted fault (12k+170 in place of 12k+182) is caught", bool(n1), str(n1))
    n2 = [n for n, v in asym_sizes(2, D(1), 800) if not v]
    check("6  planted fault (800 in place of 1100) is caught", bool(n2), str(n2))


# ---------------------------------------------------------------- 7. parity and lengths
def group7():
    def lengths(l, t, first):
        z = first(l, t)
        return z % 2 == 0 and 2 <= z <= 2 * l and t + 2 * t + z + 2 == 2 * l + 1
    ok = all(lengths(l, t, lambda l, t: 2 * l - 1 - 3 * t) for t in range(1, 40, 2) for l in range(2 * t + 2, 2 * t + 60))
    check("7  length of the cycle in (E2)", ok)
    check("7  planted fault (t even) is caught", not lengths(50, 4, lambda l, t: 2 * l - 1 - 3 * t))


def main():
    for f in (group1, group2, group3, group4, group5, group6, group7):
        f()
    print("time %.1f s" % (time.time() - T0))
    if FAILED:
        print("FAILED: " + "; ".join(FAILED))
        return 1
    print("all checks passed, all planted faults caught")
    return 0


if __name__ == "__main__":
    sys.exit(main())
