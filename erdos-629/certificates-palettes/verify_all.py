#!/usr/bin/env python3
# Single entry point: re-checks every computational claim of proof.md from the stored data, in exact
# arithmetic.  Needs python3 with numpy, and a C compiler (gcc).  No LP or SAT solver is used.
# Usage: python3 verify_all.py            (about 1 minute on one core; see README.md)
import os, sys, subprocess, time
from fractions import Fraction
from math import ceil

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lib, cells, part11, part22


def say(*a):
    print(*a, flush=True)


def compile_c():
    for src, out in (('enum_stars.c', cells.ENUM), ('dlx_cover.c', part22.DLX)):
        subprocess.run(['gcc', '-O3', '-w', '-o', out, os.path.join(HERE, src)], check=True)


def load_classes():
    import json
    with open(os.path.join(lib.DATA, 'classes.json')) as f:
        C = json.load(f)
    return {int(u): {int(t): [lib.tup(E) for E in L] for t, L in D.items()} for u, D in C.items()}


def sharpness():
    """The two jams of total 40 quoted in proof.md (not used in any proof): brute force over all paintings."""
    from itertools import product
    P = [(0, 1), (2, 3), (4, 5), (6, 7)]
    trans = [{P[i][c[i]] for i in range(4)} for c in product((0, 1), repeat=4)]
    odd = [t for t, c in zip(trans, product((0, 1), repeat=4)) if sum(c) % 2]
    even = [t for t, c in zip(trans, product((0, 1), repeat=4)) if sum(c) % 2 == 0]
    E = [(8, 9), (8, 10), (9, 10)]
    H = [set(p) | set(e) for p in P for e in E]
    jam1 = (H + odd, H + even)                                   # 20 + 20 on 11 colours
    K = [(8, 9), (10, 11)]
    M = [(8, 10), (8, 11), (9, 10), (9, 11)]
    jam2 = ([set(p) | set(g) for p in P for g in K] + odd, [set(p) | set(g) for p in P for g in M] + even)
    out = []
    for L, R in (jam1, jam2):
        pal = sorted(set().union(*L, *R))
        Lm = {lib.tmask(s) for s in L}
        Rm = {lib.tmask(s) for s in R}
        jam = all(any(l & T == 0 for l in Lm) or any(r & T == r for r in Rm) for T in range(1 << len(pal)))
        out.append((len(pal), len(Lm), len(Rm), jam))
    return out


def main():
    T0 = time.time()
    results = []
    compile_c()
    C = load_classes()

    say('== Classes of systems of t distinct triples on u points (orbit-sum completeness, non-isomorphism)')
    ok_cls = True
    for u in (10, 11, 12):
        for t in sorted(C[u]):
            good, s, dup = lib.check_class_list(u, t, C[u][t])
            ok_cls &= good
            say(f'   u={u} t={t}: {len(C[u][t])} classes, sum of orbits {s} = C({u * (u - 1) * (u - 2) // 6},{t}),'
                f' isomorphic pairs {dup}: {"OK" if good else "FAIL"}')

    say('== One-sided laws (one stored law per class, value W/M evaluated exactly)')
    vals, g = {}, {}
    for u in (10, 11, 12):
        vals[u] = cells.onesided_values(u, C)
        g[u] = cells.gtable(u, C, vals[u])
        say(f'   u={u}: ' + ', '.join(f'g({t}) >= {float(v):.6f}' for t, v in sorted(g[u].items())))
    # values used in the text
    ok_os = (g[10][0] == 42 and g[11][0] == 33 and g[12][0] == 33 and g[10][5] > 28 and g[10][6] > 25)

    say('== Theorem 1: no jam of total 39 on 11 colours (every pair covered)')
    t0 = time.time()
    ok1 = ok_cls and ok_os and part11.run(C, vals[10], g[10], say)
    say(f'   [{time.time() - t0:.0f}s]')
    results.append(('Theorem 1 (palette <= 11: total >= 40)', ok1))

    say('== Theorem 2: palette 22 at total 39; counting bounds for palettes 20, 21, 22')
    t0 = time.time()
    for n in (20, 21, 22):
        say(f'   n={n}: every degree >= ceil({n - 1}/3) = {ceil((n - 1) / 3)}, so 4N >= {n * ceil((n - 1) / 3)}, '
            f'N >= {ceil(Fraction(n * ceil((n - 1) / 3), 4))}')
    ok22, _ = part22.run(say)
    say(f'   [{time.time() - t0:.0f}s]')
    results.append(('Theorem 2 (palette 22: total >= 40; palettes 20, 21: totals >= 35, 37)', ok22))

    say('== Star laws for the cells (12,35) and (13,34)')
    starlaws = {}
    for desc, zs, ws in lib.load_laws('stars'):
        u, t, i = desc['u'], desc['t'], desc['i']
        B = lib.tup(desc['B'])
        starlaws[(u, t, i, B)] = lib.law_value(u, C[u][t][i], B, zs, ws)
    say(f'   {len(starlaws)} stored star laws evaluated exactly')

    for th, n, N, label in ((3, 12, 35, 'Theorem 3 (palette 12: total >= 36)'),
                            (4, 13, 34, 'Theorem 4 (palette 13: total >= 35)')):
        say(f'== {label}: cell ({n},{N})')
        t0 = time.time()
        ok, nst, least = cells.verify_cell(n, N, C, vals[n - 1], starlaws, say)
        ok &= ok_cls and ok_os
        say(f'   surviving labelled stars {nst}, least law value {float(least) if least else None}  [{time.time() - t0:.0f}s]')
        results.append((label, ok))

    say('== Remark (sharpness, not used): the two jams of total 40')
    for npal, nl, nr, jam in sharpness():
        say(f'   {nl} left + {nr} right lists on {npal} colours: {"a jam" if jam else "NOT a jam"}')

    say('== Summary')
    for label, ok in results:
        say(f'{label}: {"CERTIFIED" if ok else "FAILED"}')
    allok = all(ok for _, ok in results)
    say(('ALL THEOREMS CERTIFIED' if allok else 'SOME CHECK FAILED') + f'  [total {time.time() - T0:.0f}s]')
    return 0 if allok else 1


if __name__ == '__main__':
    sys.exit(main())
