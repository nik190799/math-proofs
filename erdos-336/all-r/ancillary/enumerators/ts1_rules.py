#!/usr/bin/env python3
"""
ts1_rules.py -- exact point-by-point tests of the rules of the TS1 reduction
on real prefix triples (A, n0, x).

None of the statements tested below assumes that the prefix has no saturating point, except
run-freeness (which is tested in its contrapositive, constructive form).  So every test has power
on ordinary sets (periodic sets, random sets, intervals, semigroup-type sets):

 [2.3]  saturating c  =>  c + [n0, x] inside T.A                                    (Lemma 2.3)
 [2.4]  every c with Delta(c) containing [s, s+r-1], s <= T-r:  c + (T-r-s) a1 is saturating  (run lemma)
 [6.3]  gap lemma: no A-free interval [al, be], n0 <= al <= be <= x, with be > r (al - 1)
 [4.3]  run bookkeeping: if the profile b of [1, Y] has a multiset of generators with a run
        (found here by a breadth-first search, with its multiset), then with the least witnesses u_d:
        c'' = sum k_d u_d + (T-r-s) a1  is saturating and  c'' <= (T-r) Y
 [5.1]  transition rule: lambda(c+a) in Succ(lambda(c))            for all c, c+a in [n0, Y], a in Phi
 [5.2]  type rule: for x0, x0+a, x0+a' in [n0, Y - n0]: y = x0+a+a' has levels s1+1, s2+1, h+2,
        and s1 = s2 or s1 ~ s2 is a GENERATOR of ~ (when all three colours lie in Lambda0)
 [6.1]  pruning: lambda in Lambda0 on W0 = [n0 + k a1, Y - k a1]
 [6.2]  splitting: the ~-class of lambda is constant on W1 = [al0 + n0, be0 - n0]
 [6.1b]  second pruning: if that class is C1, lambda in Core(C1) on W2
 [7.2]  if Y >= (r^2+3r+1) n0 then b is 1-bad
 [7.4]  consequence: a saturating c <= (T-r)(r^2+3r+1) n0 exists (when the profile has a run,
        which Section 8 certifies for r >= 6; for r <= 5 it is simply observed)

Mutation controls (to show the tests have power): with ~ replaced by equality, the number of
triples on which [6.2] fails is reported; with the drops removed from Succ, the number of triples on
which [5.1] fails is reported.

usage: python3 ts1_rules.py [seed=1] [nsets=400]
"""
import sys, random
from math import gcd
from functools import reduce


def T_(r):
    return r * (r + 4) // 3


# ------------------------------------------------------------------ levels of a finite set
def level_masks(A, X, J):
    """lev[j] = bit set of jA n [0, X], j = 1..J (A = sorted list of positive integers <= X)."""
    full = (1 << (X + 1)) - 1
    lev = [0, 0]
    for a in A:
        lev[1] |= 1 << a
    for j in range(2, J + 1):
        prev, cur = lev[-1], 0
        for a in A:
            cur |= prev << a
        lev.append(cur & full)
    return lev


def delta(lev, c):
    return {j for j in range(1, len(lev)) if lev[j] >> c & 1}


# ------------------------------------------------------------------ Section 7 objects (own code)
def pairs_of(b, r):
    return {(i, i + d) for d in range(1, r + 1) if b[d] for i in range(b[d], r + 2 - d)}


def succ_of(P, r, drops=True):
    S = {}
    for h in range(1, r + 1):
        S[h] = ({h + 1} if h < r else set()) | ({s for s in range(1, h + 1) if (s, h + 1) in P} if drops else set())
    return S


def core(L, succ):
    L = set(L)
    removed = 0
    while True:
        bad = [h for h in L if not (succ[h] & L) or not any(h in succ[g] for g in L)]
        if not bad:
            return L, removed
        L.discard(bad[0])          # one vertex at a time, as in the proof of Lemma 6.1
        removed += 1


def generator_related(s1, s2, h, P, r):
    typ = sorted({s1 + 1, s2 + 1, h + 2})
    return all((typ[i], typ[j]) in P for i in range(len(typ)) for j in range(i + 1, len(typ)) if typ[j] <= r + 1)


def classes(L0, succ, P, r, trivial=False):
    cl = {h: h for h in L0}

    def f(v):
        while cl[v] != v:
            v = cl[v]
        return v
    if not trivial:
        for h in L0:
            S = sorted(succ[h] & L0)
            for i in range(len(S)):
                for j in range(i + 1, len(S)):
                    if generator_related(S[i], S[j], h, P, r):
                        cl[f(S[i])] = f(S[j])
    return {h: f(h) for h in L0}


def one_bad(b, r):
    P = pairs_of(b, r)
    succ = succ_of(P, r)
    L0, _ = core(range(1, r + 1), succ)
    if 1 not in L0:
        return False
    cl = classes(L0, succ, P, r)
    C1 = {h for h in L0 if cl[h] == cl[1]}
    return 1 in core(C1, succ)[0]


def find_run(b, r, T):
    """breadth-first search over multisets of generators; returns (k, s) for a run of least top, or None."""
    gens = [(d, b[d]) for d in range(1, r + 1) if b[d]]
    full = (1 << T) - 1          # levels 0..T-1
    win = (1 << r) - 1
    seen = {}
    frontier = []
    best = None

    def visit(mask, k):
        nonlocal best
        mask &= full
        if not mask or mask in seen:
            return
        seen[mask] = k
        frontier.append(mask)
        for s in range(1, T - r + 1):
            if (mask >> s) & win == win:
                if best is None or s < best[1]:
                    best = (k, s)
                break
    for (d, bd) in gens:
        k = {d: 1}
        visit((1 << bd) | (1 << (bd + d)), k)
    while frontier:
        m = frontier.pop()
        k = seen[m]
        for (d, bd) in gens:
            k2 = dict(k)
            k2[d] = k2.get(d, 0) + 1
            visit((m << bd) | (m << (bd + d)), k2)
    return best


# ------------------------------------------------------------------ the test of one triple
class Fail(Exception):
    pass


def check(cond, *info):
    if not cond:
        raise Fail(info)


def test_triple(A_all, r, n0, stats, rnd):
    """A_all: an increasing list (long enough); the prefix triple is (A_all n [1,x], n0, x)."""
    T = T_(r)
    Ymain = (r * r + 3 * r + 1) * n0
    Phi = [a for a in A_all if a <= n0]
    a1 = Phi[0]
    X = Ymain
    A = [a for a in A_all if a <= X]
    lev = level_masks(A, X, r + 2)
    low = sum(lev[1:r + 1])
    cover = 0
    for j in range(1, r + 1):
        cover |= lev[j]
    # the triple must be a prefix triple: (C) on [n0, X]
    need = ((1 << (X + 1)) - 1) & ~((1 << n0) - 1)
    check(cover & need == need, "not a prefix triple")
    D = [lev[1] >> c & 1 for c in range(X + 1)]
    Dl = [delta(lev, c) for c in range(X + 1)]
    lam = [min(Dl[c]) if (c >= n0) else 0 for c in range(X + 1)]

    # [6.3] gap lemma on [n0, X]
    al = None
    for c in range(n0, X + 2):
        inA = (c <= X and D[c])
        if not inA and c <= X:
            if al is None:
                al = c
        else:
            if al is not None:
                be = c - 1
                check(not (be > r * (al - 1)), "[6.3] gap", al, be)
                al = None
    stats['6.3'] += 1

    for Y in sorted({Ymain, (2 * r + 5) * n0, rnd.randint((2 * r + 5) * n0, Ymain)}):
        # profile of [1, Y]
        b = [0] * (r + 1)
        wit = [0] * (r + 1)
        PY = set()
        for u in range(1, Y + 1):
            lv = sorted(j for j in Dl[u] if j <= r + 1)
            for i in range(len(lv)):
                for j in range(i + 1, len(lv)):
                    PY.add((lv[i], lv[j]))
                    d = lv[j] - lv[i]
                    if b[d] == 0 or lv[i] < b[d]:
                        b[d] = lv[i]
                        wit[d] = u
        P = pairs_of(b, r)
        check(PY <= P, "profile does not contain P_Y")
        succ = succ_of(P, r)
        succ_mut = succ_of(P, r, drops=False)
        # [5.1]
        mut_fail = False
        for c in range(n0, Y + 1):
            for a in Phi:
                if c + a > Y:
                    break
                check(lam[c + a] in succ[lam[c]], "[5.1]", c, a)
                if lam[c + a] not in succ_mut[lam[c]]:
                    mut_fail = True
                stats['5.1'] += 1
        stats['mut5.1'] += mut_fail
        # [6.1]
        L0, k = core(range(1, r + 1), succ)
        al0, be0 = n0 + k * a1, Y - k * a1
        for c in range(al0, be0 + 1):
            check(lam[c] in L0, "[6.1]", c)
        stats['6.1'] += 1
        # [5.2] on I' = [al0, be0 - n0]
        cl = classes(L0, succ, P, r)
        cl_mut = classes(L0, succ, P, r, trivial=True)
        Phis = Phi if len(Phi) <= 7 else sorted(rnd.sample(Phi, 7))
        for x0 in range(al0, be0 - n0 + 1):
            h = lam[x0]
            for a in Phis:
                if x0 + a > be0 - n0:
                    break
                for a2 in Phis:
                    if a2 <= a or x0 + a2 > be0 - n0:
                        continue
                    s1, s2 = lam[x0 + a], lam[x0 + a2]
                    y = x0 + a + a2
                    check({s1 + 1, s2 + 1, h + 2} <= Dl[y], "[5.2] levels of y", x0, a, a2)
                    check(s1 == s2 or (s1 in succ[h] and s2 in succ[h] and generator_related(s1, s2, h, P, r)),
                          "[5.2] relation", x0, a, a2)
                    stats['5.2'] += 1
        # [6.2] constancy of the class on W1
        W1 = range(al0 + n0, be0 - n0 + 1)
        check((be0 - n0) - al0 >= 3 * n0 - 3, "window too short for Lemma 3.2")
        cset = {cl[lam[c]] for c in W1}
        check(len(cset) == 1, "[6.2] class not constant", cset)
        stats['6.2'] += 1
        stats['mut6.2'] += (len({cl_mut[lam[c]] for c in W1}) > 1)
        # [6.1b]
        if 1 in L0 and cset == {cl[1]}:
            C1 = {h for h in L0 if cl[h] == cl[1]}
            CC, k2 = core(C1, succ)
            for c in range(al0 + n0 + k2 * a1, be0 - n0 - k2 * a1 + 1):
                check(lam[c] in CC, "[6.1b]", c)
            stats['6.1b'] += 1
        # [7.2]
        if Y >= Ymain:
            check(one_bad(b, r), "[7.2] profile at Y is not 1-bad", b)
            stats['7.2'] += 1
        # [4.3] + [2.4] + [7.4]
        run = find_run(b, r, T)
        if run is not None:
            k, s = run
            c0 = sum(k[d] * wit[d] for d in k)
            c2 = c0 + (T - r - s) * a1
            check(sum(k.values()) <= s <= T - r, "[4.3] count")
            check(c2 <= (T - r) * Y, "[4.3] size", c2, Y)
            A2 = [a for a in A_all if a <= c2]
            lv2 = level_masks(A2, c2, T - 1)
            check(all(lv2[j] >> c0 & 1 for j in range(s, s + r)), "[4.3] run at the witness sum", c0)
            check(all(lv2[j] >> c2 & 1 for j in range(T - r, T)), "[4.3]/[2.4] not saturating", c2)
            stats['4.3'] += 1
            if Y >= Ymain:
                stats['7.4'] += 1
                stats['ratio'] = max(stats['ratio'], c2 / n0 / ((T - r) * (r * r + 3 * r + 1)))
        elif Y >= Ymain:
            stats['norun_at_Ymain'] += 1
            check(r <= 5, "profile at Ymain is 1-bad and run-free for r >= 6", b)
    # [2.3], [2.4] on a short prefix (levels up to T needed): x = 6 * T * n0 capped
    X2 = min(3 * T * n0, 40000)
    A3 = [a for a in A_all if a <= X2]
    lv = level_masks(A3, X2, T)
    runmask = None
    for j in range(T - r, T):
        runmask = lv[j] if runmask is None else (runmask & lv[j])
    if runmask:
        c = (runmask & -runmask).bit_length() - 1          # least saturating c
        tail = ((1 << (X2 + 1)) - 1) & ~((1 << (c + n0)) - 1)
        check(lv[T] & tail == tail, "[2.3]", c)
        stats['2.3'] += 1
    # run lemma at every c <= X2 / 2 having an r-run with bottom s <= T - r
    for s in range(1, T - r + 1):
        m = lv[s]
        for j in range(s + 1, s + r):
            m &= lv[j]
        shift = (T - r - s) * a1
        m &= (1 << (X2 - shift + 1)) - 1 if X2 - shift >= 0 else 0
        check((m << shift) & ~runmask == 0 if runmask is not None else m == 0, "[2.4] run lemma", s)
        stats['2.4'] += bin(m).count('1')


# ------------------------------------------------------------------ families of sets
def minimal_n0(A, r, X):
    """least n0 such that (A n [1,X], n0, X) is a prefix triple, or None."""
    lev = level_masks(A, X, r)
    cover = 0
    for j in range(1, r + 1):
        cover |= lev[j]
    miss = ((1 << (X + 1)) - 1) & ~cover & ~1
    n0 = miss.bit_length()            # largest uncovered integer + 1
    n0 = max(n0, 2)
    while n0 <= X:
        Phi = [a for a in A if a <= n0]
        if len(Phi) >= 2 and reduce(gcd, [a - Phi[0] for a in Phi[1:]]) == 1:
            return n0
        n0 += 1
    return None


def periodic(N, E, X):
    return [n for n in range(1, X + 1) if n % N in E]


def reach_of_periodic(N, E, rmax):
    cur, cov = {0}, set()
    for j in range(1, rmax + 1):
        cur = {(x + e) % N for x in cur for e in E}
        cov |= cur
        if len(cov) == N:
            return j
    return None


def families(rnd, nsets):
    """yields (name, A_all generator function taking X, r)."""
    out = []
    # two-class sets mod T+1 (the extremal ones) and other periodic sets
    for r in range(2, 9):
        N = T_(r) + 1
        for a in range(1, N):
            E = {a, (a + 1) % N}
            if 0 not in E and reach_of_periodic(N, E, r) == r:
                out.append(("two-class {%d,%d} mod %d" % (a, a + 1, N), lambda X, N=N, E=E: periodic(N, E, X), r))
                break
    while len(out) < nsets * 0.55:
        N = rnd.randint(5, 40)
        E = set(rnd.sample(range(1, N), rnd.randint(2, 4)))
        if reduce(gcd, [e - min(E) for e in E] + [N]) != 1:
            continue
        rr = reach_of_periodic(N, E, 8)
        if rr is None or rr < 2:
            continue
        r = rr + (rnd.random() < 0.2 and rr < 8)      # sometimes test a non-minimal r as well
        out.append(("periodic %s mod %d" % (sorted(E), N), lambda X, N=N, E=E: periodic(N, E, X), r))
    while len(out) < nsets * 0.7:                      # intervals [a, oo) and unions of blocks
        a = rnd.randint(2, 12)
        r = rnd.randint(2, 7)
        out.append(("interval [%d,oo)" % a, lambda X, a=a: list(range(a, X + 1)), r))
    while len(out) < nsets * 0.85:                     # random sets of positive density
        p = rnd.choice([0.15, 0.25, 0.4])
        sd = rnd.randint(0, 10 ** 9)
        r = rnd.randint(2, 4)

        def gen(X, p=p, sd=sd):
            g = random.Random(sd)
            return [n for n in range(1, X + 1) if g.random() < p]
        out.append(("random density %.2f seed %d" % (p, sd), gen, r))
    while len(out) < nsets:                            # F + semigroup <N, N+1>, the sporadic family
        f = rnd.randint(2, 5)
        N = rnd.randint(8, 20)
        r = rnd.randint(3, 7)

        def gen(X, f=f, N=N):
            S = {0}
            for i in range(0, X // N + 1):
                for j in range(0, X // N + 1 - i):
                    S.add(i * N + j * (N + 1))
            return sorted({f + e + s for e in (0, 1) for s in S if f + e + s <= X})
        out.append(("%d+{0,1}+<%d,%d>" % (f, N, N + 1), gen, r))
    return out


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    nsets = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    rnd = random.Random(seed)
    keys = ['2.3', '2.4', '6.3', '4.3', '5.1', '5.2', '6.1', '6.2', '6.1b', '7.2', '7.4',
            'mut5.1', 'mut6.2', 'norun_at_Ymain']
    stats = {k: 0 for k in keys}
    stats['ratio'] = 0.0
    tested, skipped, byr = 0, 0, {}
    for (name, gen, r) in families(rnd, nsets):
        # find n0 on a generous initial segment, then build the triple with x = (r^2+3r+1) n0
        X0 = 2500
        A0 = gen(X0)
        n0 = minimal_n0(A0, r, X0)
        if n0 is None or n0 > 150:
            skipped += 1
            continue
        n0 += rnd.choice([0, 0, 1, 3])                 # n0 need not be minimal
        Xneed = max(T_(r) * (r * r + 3 * r + 1) * n0 // 1, 3 * T_(r) * n0)
        if (r * r + 3 * r + 1) * n0 > 60000:
            skipped += 1
            continue
        A_all = gen(min(Xneed, 400000))
        try:
            test_triple(A_all, r, n0, stats, rnd)
        except Fail as e:
            if e.args[0][0] == "not a prefix triple":
                skipped += 1
                continue
            print("FAILURE on", name, "r", r, "n0", n0, e.args)
            raise SystemExit(1)
        tested += 1
        byr[r] = byr.get(r, 0) + 1
    print("triples tested: %d (skipped %d);  by r: %s" % (tested, skipped, dict(sorted(byr.items()))))
    for k in keys[:11]:
        print("  [%s] instances checked: %d, failures: 0" % (k, stats[k]))
    print("  largest (c''/n0) / C_r over the triples of [7.4]: %.4f" % stats['ratio'])
    print("  1-bad profiles at Y = (r^2+3r+1) n0 with no run (possible only for r <= 5): %d" % stats['norun_at_Ymain'])
    print("  mutation 'no drops in Succ':  [5.1] violated on %d profiles" % stats['mut5.1'])
    print("  mutation '~ is equality':     [6.2] violated on %d profiles" % stats['mut6.2'])
    print("ALL TESTS PASSED")


if __name__ == '__main__':
    main()
