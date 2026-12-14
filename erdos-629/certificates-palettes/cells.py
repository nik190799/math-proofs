# Cells (n, N) = (12, 35) and (13, 34): every colour type of degree <= floor(4N/n) that the type
# conditions admit is excluded, star by star (proof.md Sec. 6 and 7).
import os, json
from fractions import Fraction
from math import comb
import lib

ENUM = os.path.join('/tmp', 'palette_cert_enum')        # compiled from enum_stars.c by verify_all.py


def level_value(u):
    """Value of the structure-free law on u points (all t): Z uniform among the k-sets, k = u/2, or the
    even mixture of the (u-1)/2- and (u+1)/2-sets when u is odd (proof.md Section 3)."""
    from itertools import combinations
    ks = [u // 2] if u % 2 == 0 else [u // 2, u // 2 + 1]
    zs = [lib.tmask(Z) for k in ks for Z in combinations(range(u), k)]
    return lib.law_value(u, (), None, zs, [1] * len(zs))


def onesided_values(u, C, laws=None):
    """Certified one-sided values of every class on u points, from the stored laws (checked exactly)."""
    if laws is None:
        laws = lib.load_laws(f'os_u{u}')
    vals = {}
    for desc, zs, ws in laws:
        assert desc['u'] == u
        t, i = desc['t'], desc['i']
        vals[(t, i)] = lib.law_value(u, C[u][t][i], None, zs, ws)
    for t in C[u]:
        assert all((t, i) in vals for i in range(len(C[u][t]))), 'class without law'
    return vals


def gtable(u, C, vals):
    g = {0: level_value(u)}
    for t in C[u]:
        g[t] = min(vals[(t, i)] for i in range(len(C[u][t])))
    return g


def cell_plan(n, N, C, vals, log=print):
    """Yields (NL, l, r, t, s, thr, need, i, A) for every low type at every feasible |L| <= N/2 and every
    class A (t triples on u = n-1 points, t = min(l,r)) whose certified one-sided value is <= thr."""
    u = n - 1
    g = gtable(u, C, vals)
    LIM = (4 * N) // n
    for NL in range(N // 2 + 1):
        if not lib.level_ok(n, N, NL):
            continue
        T = lib.admissible_types(n, N, NL, g)
        if not T or not lib.realisable(n, N, NL, T):
            continue
        low = [x for x in T if sum(x) <= LIM]
        log(f'   |L| = {NL}: {len(T)} admissible types, of degree <= {LIM}: {low}')
        for l, r in low:
            t, s = min(l, r), max(l, r)
            assert 1 <= t <= max(C[u]), ('type outside the tables', l, r)
            thr = N - l - r
            Lo, Ro = NL - l, N - NL - r
            Lb, Lr = (Lo, Ro) if l <= r else (Ro, Lo)
            need = lib.need_vector(u, Lb, Lr)
            for i, A in enumerate(C[u][t]):
                if vals[(t, i)] <= thr:
                    yield NL, l, r, t, s, thr, need, i, A


def cell_stars(n, N, C, vals=None):
    """Labelled surviving stars (u, t, i, A, B) of the cell (used to generate laws)."""
    u = n - 1
    if vals is None:
        vals = onesided_values(u, C)
    for NL, l, r, t, s, thr, need, i, A in cell_plan(n, N, C, vals, log=lambda *a: None):
        for B in lib.enum_survivors(ENUM, u, A, s, need):
            yield (u, t, i, A, B)


def verify_cell(n, N, C, vals, starlaws, log=print):
    """Re-runs the enumeration of the cell; every labelled surviving star must have a stored law of exact
    value > N - d.  Returns (ok, number of stars, least value)."""
    u = n - 1
    ok = True
    nst = 0
    least = None
    for NL, l, r, t, s, thr, need, i, A in cell_plan(n, N, C, vals, log):
        Bs = lib.enum_survivors(ENUM, u, A, s, need)
        for B in Bs:
            # independent re-check of the survival conditions by direct counting
            assert len({p for x in list(A) + list(B) for p in x}) == u
            assert all(lib.bad_count(u, A, B, k) >= need[k - 1] for k in range(1, u) if need[k - 1] > 0)
            key = (u, t, i, tuple(B))
            if key not in starlaws:
                log(f'      no law for star {key}')
                ok = False
                continue
            v = starlaws[key]
            nst += 1
            least = v if least is None or v < least else least
            if not v > thr:
                ok = False
                log(f'      star {key} has value {v} <= {thr}')
        if Bs:
            log(f'      ({l},{r}) thr {thr}, class {t}:{i}: {len(Bs)} labelled stars survive the lemma; '
                f'least law value {float(min(starlaws[(u, t, i, tuple(B))] for B in Bs)):.4f}')
    return ok, nst, least
