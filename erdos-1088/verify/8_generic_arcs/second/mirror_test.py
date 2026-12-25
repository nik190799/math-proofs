# mirror_test.py: test (not a proof) of the joining rule of certificate.cpp, the mirror rule of Lemma 21, with planted errors.
# At single shapes (sym), (in), (out), many of them rational or on curves where two chords are equal, this program finds from the definition all points z that
# keep {O,p1,...,p4} tame (O and the unit circle excluded, in (sym) also the axis), joins two of them if all ten sets {z,z',x,y} repeat a distance, and computes
# the largest clique.  The clique number that certificate.cpp gives in a box of width 2e-9 about the shape must not be smaller.  The formulas are separate from certificate.cpp.
# Then the test is repeated with two planted errors: pair = a pair z, z' with two points of {O,p1,...,p4} equally far from z and z' is never joined;
# line = the sign of the offset of the mirror line p_ip_j is wrong.  Both must be found.  Floating point with tolerance 1e-10.
# usage: mirror_test.py WORKDIR (for the compiled programs).  Exit status 0 iff the true rule passes and both planted errors are found.
import sys, os, re, subprocess, random, itertools as it
from math import sin, cos, pi, hypot, sqrt
import networkx as nx
W = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True)
F = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'first'); E = 1e-10; random.seed(77)
src = open(os.path.join(F, 'certificate.cpp')).read()
def plant(a, b): assert src.count(a) == 1, a; return src.replace(a, b)
PROG = {'true': src, 'pair': plant('__builtin_popcount(m)<=2&&(m&cert)', '__builtin_popcount(m)<=1&&(m&cert)'), 'line': plant('c=e.hC[i][j];}\n', 'c=-e.hC[i][j];}\n')}
for k, s in PROG.items():
    open(f'{W}/{k}.cpp', 'w').write(s)
    subprocess.run(['g++', '-O1', '-march=native', '-ffp-contract=off', '-frounding-math', '-std=c++17', '-w', '-o', f'{W}/{k}', f'{W}/{k}.cpp'], check=True)
d2 = lambda p, q: (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2
def rep(*q):
    e = sorted(d2(x, y) for x, y in it.combinations(q, 2)); return any(b - a < E for a, b in zip(e, e[1:]))
def meet(c, k):                                                     # c, k: ('l', a, b, c): ax+by=c with a^2+b^2=1, or ('c', x, y, r^2)
    if c[0] == 'l' == k[0]:
        D = c[1] * k[2] - c[2] * k[1]
        return [] if abs(D) < 1e-9 else [((c[3] * k[2] - c[2] * k[3]) / D, (c[1] * k[3] - c[3] * k[1]) / D)]
    if c[0] == 'l': c, k = k, c
    if k[0] == 'c':
        a, b = 2 * (k[1] - c[1]), 2 * (k[2] - c[2]); n = hypot(a, b)
        if n < 1e-9: return []
        k = ('l', a / n, b / n, (c[3] - k[3] + k[1] ** 2 + k[2] ** 2 - c[1] ** 2 - c[2] ** 2) / n)
    d = k[3] - k[1] * c[1] - k[2] * c[2]; h = c[3] - d * d
    if h < -1e-12: return []
    h = sqrt(h) if h > 1e-12 else 0
    return [(c[1] + k[1] * d - s * k[2] * h, c[2] + k[2] * d + s * k[1] * h) for s in ((1, -1) if h else (0,))]
def clique(f, L, t):
    A = [[0, (1 - t) / 2, (1 + t) / 2, 1], [0, t, .5, 1], [0, t, 2 * t, 1]][f]; B = [(0., 0.)] + [(cos(L * x), sin(L * x)) for x in A]; C = {}
    for T in it.combinations(B, 3):
        e = [d2(T[0], T[1]), d2(T[1], T[2]), d2(T[0], T[2])]
        if min(abs(e[0] - e[1]), abs(e[1] - e[2]), abs(e[0] - e[2])) < E: continue
        for u, v in it.combinations(T, 2):
            a, b = u[0] - v[0], u[1] - v[1]; n = hypot(a, b); c = ('l', a / n, b / n, (a * (u[0] + v[0]) + b * (u[1] + v[1])) / 2 / n)
            C[('l', round(abs(c[1]), 8), round(abs(c[2]), 8), round(abs(c[3]), 8), c[1] * c[2] > 1e-9, c[1] * c[3] > 1e-9)] = c
        for u in T:
            for r in e: C[('c', round(u[0], 8), round(u[1], 8), round(r, 8))] = ('c', u[0], u[1], r)
    Z = []; ax = (B[1][0] + B[4][0], B[1][1] + B[4][1]); n = hypot(*ax)
    for c, k in it.combinations(C.values(), 2):
        for z in meet(c, k):
            if abs(z[0] ** 2 + z[1] ** 2 - 1) < 1e-8 or f == 0 and abs(ax[0] * z[1] - ax[1] * z[0]) < 1e-8 * n: continue
            if any(d2(z, p) < 1e-10 for p in B) or any(d2(z, p) < 1e-12 for p in Z): continue
            if all(rep(z, *T) for T in it.combinations(B, 3)): Z.append(z)
    G = nx.Graph(); G.add_nodes_from(range(len(Z)))
    G.add_edges_from((i, j) for i, j in it.combinations(range(len(Z)), 2) if all(rep(Z[i], Z[j], x, y) for x, y in it.combinations(B, 2)))
    return max(map(len, nx.find_cliques(G)), default=0)
S = []; R = random.uniform
for f, T in ((0, 1), (1, .5), (2, .5)):
    S += [(f, R(.3, 3.), R(.05 * T, .95 * T)) for _ in range(5)]
    for m in (5, 6, 7, 8, 9, 10, 12, 15):                            # all four points at multiples of pi/m
        for s in range(3, m):
            for j in range(1, s):
                if f == 0 and ((s - j) % 2 or 3 * j == s) or f and 2 * j >= s or f == 1 and (s % 2 or 4 * j == s) or f == 2 and s in (3 * j, 4 * j): continue
                if pi * s / m < 3.04: S.append((f, pi * s / m, j / s))
for _ in range(10):                                                  # curves on which a chord equals the radius
    t = R(.05, .95)
    S += [(f, L, t) for f, L in ((0, 4 * pi / 3 / (1 + t)), (0, 2 * pi / 3 / (1 - t)), (2, 2 * pi / 3 / (1 - t / 2)), (1, pi / 3 / t)) if .3 < L < 3.04 and (f == 0 or t < .49)]
less = dict.fromkeys(PROG, 0); top = 0
for f, L, t in S:
    true = clique(f, L, t); top = max(top, true)
    for k in PROG:
        o = subprocess.run([f'{W}/{k}', str(f), '0', '1', '1', repr(L - 1e-9), repr(L + 1e-9), repr(t - 1e-9), repr(t + 1e-9), '12', '1e-7', '1', '1', 'dbg'], cwd=F, capture_output=True, text=True).stdout
        less[k] += int(re.search(r'clique (\d+)', o).group(1)) < true
ok = less['true'] == 0 and less['pair'] > 0 and less['line'] > 0
print('shapes', len(S), 'largest clique', top, '| clique number of certificate.cpp too small: true rule', less['true'], ', planted pair', less['pair'], ', planted line', less['line'])
print('RESULT', 'mirror rule passed, both planted errors found' if ok else 'FAILED'); sys.exit(not ok)
