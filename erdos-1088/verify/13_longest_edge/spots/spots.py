# spots.py PATTERN TIME: S inside small discs ("spots") about the points of a pattern; which size vectors are possible?   [exact finite, SAT]
# Rules used (all necessary for a tame S with (H1) if the spots are small enough, see the proof of Lemma 47):
#  E  distances can be equal only if they belong to the same macro class (tiny ones form one class); equality is transitive
#  T  every 4 points repeat a distance;  I  every 3 points of one spot repeat a distance (needs |S| >= 16, discs of radius < 1/54: Lemma 37)
#  C  a circle about z has <= 3 points of S if all candidate spots are seen from z in an open half plane, else <= 4
#  B  <= 3 points on the bisector of any pair;  O  for p, p' in one spot P all z outside P with |zp| = |zp'| lie in spots on one line through P
import sys, time
from math import *
from itertools import combinations as C, product
from pysat.solvers import Solver
g = (sqrt(5) - 1) / 2; e = lambda r, t: (r * cos(radians(t)), r * sin(radians(t)))
R = 1 / (2 * sin(radians(72)))
PAT = {'pent': [(0, 0)] + [e(R, 90 + 72 * i) for i in range(5)],
       'rhomb': [(0, 0), (1, 0), (.5, 1 / sqrt(12)), (.5, -1 / sqrt(12)), (.5, 0)],
       'hex': [(0, 0), (1, 0), (.5, 0)] + [(.5 + x / 4, y * sqrt(3) / 4) for x in (-1, 1) for y in (-1, 1)],
       'dode': [(0, 0), (1, 0), (.5, sqrt(3) / 2), (1 - sqrt(3) / 2, .5), (sqrt(3) / 2, .5), (.5, sqrt(3) / 2 - 1)]}
def build(P, sz, rules='TICBO'):
    pt = [i for i in range(len(P)) for _ in range(sz[i])]; n = len(pt); d = lambda i, j: hypot(P[i][0] - P[j][0], P[i][1] - P[j][1])
    cls = lambda p, q: round(d(pt[p], pt[q]), 6); pr = list(C(range(n), 2)); G = {}
    for q in pr: G.setdefault(cls(*q), []).append(q)
    v = {}; cl = []
    for k, L in G.items():
        for a, b in C(L, 2): v[a, b] = len(v) + 1
    def E(p, q, r, s):
        a = (min(p, q), max(p, q)); b = (min(r, s), max(r, s))
        if a == b: return True
        if cls(*a) != cls(*b): return False
        return v[min(a, b), max(a, b)]
    for L in G.values():
        for a, b, c in C(L, 3):
            x, y, z = v[a, b], v[a, c], v[b, c]; cl += [[-x, -y, z], [-x, y, -z], [x, -y, -z]]
    for Q in C(range(n), 4) if 'T' in rules else []:
        w = [E(*a, *b) for a, b in C(list(C(Q, 2)), 2)]; cl.append([x for x in w if x])
    for Q in C(range(n), 3) if 'I' in rules else []:
        if len({pt[i] for i in Q}) == 1: w = [E(*a, *b) for a, b in C(list(C(Q, 2)), 2)]; cl.append(w)
    for z in range(n) if 'C' in rules else []:
        M = {}
        for w in range(n):
            if w != z and pt[w] != pt[z]: M.setdefault(cls(z, w), []).append(w)
        for L in M.values():
            an = sorted({atan2(P[pt[w]][1] - P[pt[z]][1], P[pt[w]][0] - P[pt[z]][0]) for w in L}); gaps = [b - a for a, b in zip(an, an[1:])] + [an[0] + 2 * pi - an[-1]]
            cap = 3 if max(gaps) > pi + .3 else 4
            for Q in C(L, cap + 1): cl.append([-E(z, Q[0], z, x) for x in Q[1:]])
    for p, q in pr:
        t = [(z, E(z, p, z, q)) for z in range(n) if z not in (p, q)]; t = [(z, x) for z, x in t if x]
        if 'B' in rules:
            for Q in C(t, 4): cl.append([-x for _, x in Q])
        if 'O' in rules and pt[p] == pt[q]:
            for (z, x), (w, y) in C(t, 2):
                a, b, c = P[pt[p]], P[pt[z]], P[pt[w]]
                if pt[z] != pt[p] and pt[w] != pt[p] and pt[z] != pt[w]:
                    cr = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
                    if abs(cr) > .2 * d(pt[p], pt[z]) * d(pt[p], pt[w]): cl.append([-x, -y])
    return cl, v
def solve(P, sz, rules='TICBO', name='glucose4'):
    cl, v = build(P, sz, rules)
    with Solver(name=name, bootstrap_with=cl) as s: return s.solve()
if __name__ == '__main__':
    P = PAT[sys.argv[1]]; lim = float(sys.argv[2]); t0 = time.time()
    for sz in [(1,1,1,1,1,1), (2,1,1,1,1,1), (1,2,1,1,1,1), (2,2,1,1,1,1), (1,2,2,1,1,1), (1,2,1,2,1,1), (1,2,2,2,1,1), (1,2,2,1,2,1),(2,2,2,2,2,2),(0,3,3,0,0,0),(0,3,3,3,0,0),(0,3,3,0,3,0),(3,3,3,0,0,0),(0,4,4,0,0,0),(0,3,3,3,3,3), (3,3,3,3,3,3)]:
        if time.time() - t0 > lim: break
        t = time.time(); print(sz, sum(sz), solve(P, sz), '%.1f s' % (time.time() - t), flush=True)
