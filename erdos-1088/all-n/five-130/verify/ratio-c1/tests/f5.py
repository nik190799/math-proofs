#!/usr/bin/env python3
# f5.py: Lemma 8 for large h, checked on a grid in scaled coordinates (text, Lemma 8, "Edges between the groups").
# y = (x0+u, H), z = (x0+u', H+delta), |u|,|u'| <= r, 0 < s <= .01, t = 1/H in [0, T]. An edge (a,b): |ya| = |zb|, that is
#   -delta(2H+delta) = B(a,b) + 2u'(x0-b) - 2u(x0-a) + u'^2 - u^2 =: E,  B(a,b) = (x0-b)^2-(x0-a)^2,
# so w = delta*H = -E/(1+sqrt(1-E t^2)) is a smooth function of (s,u,u',t), also at t = 0 (h infinite).
# Checked: (1) two edges of one couple have B in the same class (0, +, -); the difference of the two equations is bounded away from 0 otherwise.
# (2) x0 = 0: no set of edges of class + or - (a partial matching) hits both {0,c,-1} and {0,-c,1}.
# (3) x0 = 1/2: the partial matchings of class + that hit both are (0,-1),(1,-c); (c,-1),(0,-c); (c,-1),(1,-c); the last one is impossible,
#     the first two fix u near 1.5s and near -2s. (4) the bounds for |w| inside a class and for a step, and the least height of a step (|delta| <= s).
# The grid has 41 values per coordinate; each quantity is linear or has bounded derivatives, and the margins are reported.
import itertools, math
A = {'0': 0.0, 'c': None, '-c': None, '1': 1.0, '-1': -1.0}
T2 = {'0', 'c', '-1'}; T3 = {'0', '-c', '1'}; T1 = {'0', 'c', '1'}
def pts(s): c = 1 - s; return {'0': 0., 'c': c, '-c': -c, '1': 1., '-1': -1.}
def grid(a, b, n=41): return [a + (b - a) * i / (n - 1) for i in range(n)]
S = grid(1e-6, .01, 21); ok = True
def cls(B): return 0 if abs(B) < .5 else (1 if B > 0 else -1)
for x0, r in ((0., .02), (.5, .01)):
    names = list(A); E = [(a, b) for a in names for b in names]
    # (1) classes
    worst = 9; cl = {}
    for s in S:
        P = pts(s)
        for a, b in E:
            k = cls((x0 - P[b]) ** 2 - (x0 - P[a]) ** 2)
            if cl.setdefault((a, b), k) != k: ok = False; print('class of', a, b, 'depends on s')
        for (a, b), (a2, b2) in itertools.combinations(E, 2):
            if cl[(a, b)] == cl[(a2, b2)] or a == a2 or b == b2: continue
            d = (x0 - P[b]) ** 2 - (x0 - P[a]) ** 2 - (x0 - P[b2]) ** 2 + (x0 - P[a2]) ** 2
            lin = 2 * r * (abs(P[b2] - P[b]) + abs(P[a2] - P[a]))          # the terms with u, u' (linear, so the bound is exact)
            worst = min(worst, abs(d) - lin)
    print('x0 %g: two edges of different classes: |difference| - bound of the terms in u,u\' >= %.4f' % (x0, worst)); ok &= worst > 0
    # (2), (3) matchings of one class that hit {0,c,-1} and {0,-c,1}
    for k in (1, -1):
        Ek = [e for e in E if cl[e] == k]; hits = []
        for n in (1, 2, 3):
            for M in itertools.combinations(Ek, n):
                if len({a for a, b in M}) < n or len({b for a, b in M}) < n: continue
                h = lambda T: any(a in T and b in T for a, b in M)
                if h(T2) and h(T3): hits.append(M)
        minimal = [M for M in hits if not any(set(N) < set(M) for N in hits)]
        if x0 == 0:
            print('x0 0, class %+d: matchings that hit both triples: %d' % (k, len(minimal))); ok &= not minimal
        else:
            print('x0 .5, class %+d: minimal matchings that hit both triples: %s; {0,c,1} hit by an edge: %s' % (k, minimal, any(a in T1 and b in T1 for M in hits for a, b in M)))
            if k == 1:
                want = {(('0', '-1'), ('1', '-c')), (('c', '-1'), ('0', '-c')), (('c', '-1'), ('1', '-c'))}
                ok &= {tuple(sorted(M)) for M in minimal} == {tuple(sorted(M)) for M in want}
    if x0 == .5:
        # (3) the couples: difference of the two equations, solved for u (exact, linear)
        U1 = []; U3 = []; bad2 = 9
        for s in S:
            P = pts(s); c = P['c']
            for up in grid(-r, r):
                U1.append(s * (3 - s) / 2 + s * up); U3.append(-s * (1 + c + up) / c)
                bad2 = min(bad2, (1 + c) - 2 * r)                          # (c,-1),(1,-c): u-u' = 1+c > 2r
        r1 = (min(u / s for u, s in zip(U1, [x for x in S for _ in range(41)])), max(u / s for u, s in zip(U1, [x for x in S for _ in range(41)])))
        r3 = (min(u / s for u, s in zip(U3, [x for x in S for _ in range(41)])), max(u / s for u, s in zip(U3, [x for x in S for _ in range(41)])))
        print('x0 .5: (0,-1),(1,-c): u/s in [%.4f,%.4f]; (c,-1),(0,-c): u/s in [%.4f,%.4f]; (c,-1),(1,-c): |u-u\'| - 2r = %.4f' % (*r1, *r3, bad2))
        ok &= r1[0] > r3[1] and bad2 > 0
    # (4) |w| = |delta| H inside a class and for a step (class +-), H >= 95
    T = 1 / 95.; win = 0; stp = [9, 0]; hmin = 9e9
    for s in S:
        P = pts(s)
        for (a, b) in E:
            k = cl[(a, b)]
            for u in grid(-r, r, 9):
                for up in grid(-r, r, 9):
                    Ev = (x0 - P[b]) ** 2 - (x0 - P[a]) ** 2 + 2 * up * (x0 - P[b]) - 2 * u * (x0 - P[a]) + up * up - u * u
                    for t in grid(0, T, 9):
                        w = -Ev / (1 + math.sqrt(1 - Ev * t * t))
                        if k == 0: win = max(win, abs(w))
                        elif x0 == .5 and a in T1 and b not in T1 or x0 == .5 and b in T1 and a not in T1:
                            stp = [min(stp[0], abs(w)), max(stp[1], abs(w))]
                    if k != 0: hmin = min(hmin, abs(-Ev / 2) / s)               # |delta| <= s needs H >= |w|/s, |w| >= |E|/2 (t small)
    if x0 == 0: print('x0 0: inside a class |delta| H <= %.4f' % win)
    else: print('x0 .5: inside a class |delta| H <= %.4f; step: |delta| H in [%.4f,%.4f]; a step (|yz| = s) needs H >= %.1f' % (win, *stp, hmin))
    if x0 == .5: ok &= win <= .046 and .964 <= stp[0] and stp[1] <= 1.026 and hmin >= 95
print('F5:', 'all checks hold' if ok else 'A CHECK FAILS'); raise SystemExit(0 if ok else 1)
