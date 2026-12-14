# Palette 11 at total 39 (proof.md Sec. 4).
from itertools import combinations
import lib

U10 = list(range(10))
TR10 = lib.triples(10)
F5 = list(combinations(U10, 5))
# bit i of MISS[a] (CONT[a]): the i-th 5-subset of U misses (contains) the triple a
MISS = {a: sum(1 << i for i, f in enumerate(F5) if not set(a) & set(f)) for a in TR10}
CONT = {a: sum(1 << i for i, f in enumerate(F5) if set(a) <= set(f)) for a in TR10}
FOUR = [(4, 4), (5, 5), (6, 6), (6, 7)]      # the types (l, r) of degree <= 13 that survive the tables (l <= r)


def maxbad(A, r):
    """max over all sets B of at most r triples of U of |X_A & C_B|, where X_A = 5-sets missing some A-triple
    and C_B = 5-sets containing some B-triple (exact branch and bound; the bound used at each node is the
    current count plus the k largest single-triple gains, which is valid by the union bound)."""
    X = 0
    for a in A:
        X |= MISS[a]
    w = sorted((((CONT[b] & X).bit_count(), b) for b in TR10), reverse=True)
    W = [x[0] for x in w]
    Mk = [CONT[x[1]] & X for x in w]
    best = [0]

    def dfs(i, k, cur):
        c = cur.bit_count()
        if c > best[0]:
            best[0] = c
        if k == 0:
            return
        for j in range(i, len(W)):
            if c + sum(W[j:j + k]) <= best[0]:
                return
            dfs(j + 1, k - 1, cur | Mk[j])

    dfs(0, r, 0)
    return best[0]


def run(C, vals, g, log=print):
    N, n = 39, 11
    ok = True
    # (a) low types admitted by the tables, at every |L| (no side normalisation)
    low = set()
    for NL in range(N + 1):
        if not lib.level_ok(n, N, NL):
            continue
        for l, r in lib.admissible_types(n, N, NL, g):
            if l + r <= 13:
                low.add((min(l, r), max(l, r)))
    log(f'   types of degree <= 13 admitted by 3d >= 10, (K1) and the one-sided tables (up to l <-> r): {sorted(low)}')
    ok &= sorted(low) == FOUR
    # (b) the valid-5-set lemma kills them
    for t, s in FOUR:
        d = t + s
        thr = N - d
        budget = 252 - 6 * thr - 1
        As = [A for i, A in enumerate(C[10][t]) if vals[(t, i)] <= thr]
        mb = max(maxbad(A, s) for A in As)
        good = mb <= budget
        ok &= good
        log(f'   ({d};{t},{s}): {len(As)} classes of {t} triples with one-sided value <= {thr}; '
            f'max_B |X_A & C_B| = {mb} <= {budget}: V >= {252 - mb} > 6*{thr} = {6 * thr}: {"killed" if good else "FAIL"}')
    # (c) no profile without them
    feas = []
    for NL in range(N + 1):
        if not lib.level_ok(n, N, NL):
            continue
        T = [x for x in lib.admissible_types(n, N, NL, g) if (min(x), max(x)) not in FOUR]
        if T and lib.realisable(n, N, NL, T):
            feas.append(NL)
    log(f'   |L| (0..39) admitting a degree profile once these types are removed: {feas}')
    ok &= not feas
    return ok
