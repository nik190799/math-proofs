# third.py PATTERN N SOLVER [SKIP...]: Lemma 47, the other complete encoding, written from the text only; shares no code with first.py and second.py. No N points of S lie in the discs.
# One variable for each pair of distances that can be equal; all of (U1) to (U5) are given to the solver at once for each size vector; no grid of directions.
# (U6) and "two discs whose centres have distance > 1 + 2 RADIUS are not both occupied" are used for the size vectors.
# SOLVER: cadical153 or glucose4. SKIP: rules left out (tests): tame U2 U3 U4 U5 U6 far. RADIUS=x in the environment changes the radius (tests).
# Exit status 0 if every size vector is refuted, 1 if one is satisfiable or a limit of time (LIMIT seconds, default 1500) is reached.
import sys, os, math, time, itertools as I
import numpy as np
from pysat.solvers import Solver
s3 = math.sqrt(3); f5 = (1+math.sqrt(5))/2
def pentagon():                                       # vertices 0 and 2 are a and b
    z0, z2 = complex(1, 0), complex(math.cos(.8*math.pi), math.sin(.8*math.pi)); V = [complex(math.cos(.4*math.pi*k), math.sin(.4*math.pi*k)) for k in range(5)]
    g = lambda z: ((z-z0)/(z2-z0)).conjugate(); xy = lambda z: (g(z).real, g(z).imag)
    return [xy(V[k]) for k in (0, 2, 1, 3, 4)], [xy(-v/f5**2) for v in V], xy(0)
A, X5, O = pentagon(); a, b = (0., 0.), (1., 0.)
PAT = {'P': (A+[O], .015), 'PG': (A+X5+[O], .01),
 'R': ([a, b, (.5, 0), (.5, 1/(2*s3)), (.5, -1/(2*s3))], .0235),
 'Ta': ([a, b, (.5, 0)]+[(x, y) for x in (.25, .75) for y in (s3/4, -s3/4)], .0235),
 'Tb': ([a, b, (.5, 0), (.25, s3/4), (.75, s3/4), (.5, s3/2)], .0235),
 'L5': ([a, b]+[(k/5, 0) for k in (1, 2, 3, 4)], .0235), 'L3': ([a, b, (1/3, 0), (2/3, 0)], .0235),
 'Q': ([a, b, (.5, 0), (.5, .5), (.5, -.5)]+[(x, y) for x in ((3-s3)/4, (1+s3)/4) for y in ((s3-1)/4, (1-s3)/4)], .0235),
 'H': ([a, b]+[(.5, s*(1-s3/2)) for s in (1, -1)]+[(1-s3/2, s/2) for s in (1, -1)]+[(.5, s3/2), (s3/2, .5)]+[((3-s3)/2, s*(s3-1)/2) for s in (1, -1)], .01)}
def symmetries(C):                                    # reflections in ab and in x = 1/2 that map the pattern to itself
    r = []
    for u in (0, 1):
        for v in (1, -1):
            g = [[j for j, z in enumerate(C) if math.dist(z, ((1-x) if u else x, v*y)) < 1e-9] for x, y in C]
            if all(g): r.append([x[0] for x in g])
    return r
def refuted(C, R, v, solver, skip):
    cl = [c for c, k in enumerate(v) for _ in range(k)]; pts = range(len(cl)); prs = list(I.combinations(pts, 2)); ix = {}; out = []
    for k, (i, j) in enumerate(prs): ix[i, j] = ix[j, i] = k
    d = [math.dist(C[cl[i]], C[cl[j]]) for i, j in prs]; m = len(prs); eq = {}
    for x in range(m):
        for y in range(x):
            if abs(d[x]-d[y]) <= 4*R+1e-9: eq[x, y] = eq[y, x] = len(eq)//2+1
    some = lambda L: out.append([eq[q] for q in L if q in eq])
    def no(L, then=()):                               # not all equations of L, or one of "then"
        if all(q in eq for q in L): out.append([-eq[q] for q in L]+[eq[q] for q in then if q in eq])
    for x, y, z in I.combinations(range(m), 3):
        for p, q, r in ((x, y, z), (y, z, x), (z, x, y)): no([(p, q), (q, r)], [(p, r)])
    for q in I.combinations(pts, 4):
        D = [ix[p] for p in I.combinations(q, 2)]; no([(D[0], y) for y in D[1:]])
        if 'tame' not in skip: some(I.combinations(D, 2))
    for q in I.combinations(pts, 3):
        if cl[q[0]] == cl[q[2]]: some(I.combinations([ix[p] for p in I.combinations(q, 2)], 2))
    def half(z, W):                                   # the discs W are seen from every point of disc z in an open half plane
        if z in W: return False
        T = [(math.atan2(C[w][1]-C[z][1], C[w][0]-C[z][0]), math.asin(min(1, 2*R/math.dist(C[w], C[z])))+1e-9) for w in W]
        for t0, _ in T:
            S = [((t-t0+math.pi) % (2*math.pi)-math.pi, e) for t, e in T]
            if max(abs(t) for t, _ in S) < math.pi-.01 and max(t+e for t, e in S)-min(t-e for t, e in S) < math.pi: return True
        return False
    memo = {}
    for z in pts:
        o = [p for p in pts if p != z]
        if 'U2' in skip: break
        for q in I.combinations(o, 5): no([(ix[z, q[0]], ix[z, w]) for w in q[1:]])
        for q in I.combinations(o, 4):
            if any((ix[z, q[0]], ix[z, w]) not in eq for w in q[1:]): continue
            k = (cl[z], tuple(sorted({cl[w] for w in q})))
            if k not in memo: memo[k] = half(*k)
            if memo[k]: no([(ix[z, q[0]], ix[z, w]) for w in q[1:]])
    def strip(Z, W, M):
        ar = abs((W[0]-Z[0])*(M[1]-Z[1])-(W[1]-Z[1])*(M[0]-Z[0])); return ar <= (2*R+1e-9)*max(math.dist(Z, W), math.dist(Z, M), math.dist(W, M))
    for p, q in prs:
        if 'U3' in skip: break
        e = {z: (ix[z, p], ix[z, q]) for z in pts if z not in (p, q) and (ix[z, p], ix[z, q]) in eq}; P, Q = C[cl[p]], C[cl[q]]
        for f in I.combinations(e, 4): no([e[z] for z in f])
        for z, w in I.combinations(e, 2):
            if cl[z] != cl[w] and not strip(C[cl[z]], C[cl[w]], ((P[0]+Q[0])/2, (P[1]+Q[1])/2)): no([e[z], e[w]])
    if 'U4' not in skip:
        for z in I.combinations(pts, 3):
            E = {p: [(ix[p, z[0]], ix[p, z[1]]), (ix[p, z[0]], ix[p, z[2]])] for p in pts if p not in z}
            for p, q in I.combinations([p for p in E if E[p][0] in eq and E[p][1] in eq], 2): no(E[p]+E[q])
    if 'U5' not in skip:
        for (p, q), (u, w) in I.combinations(prs, 2):
            if len({p, q, u, w}) < 4: continue
            for z, y in I.combinations([z for z in pts if z not in (p, q, u, w) and (ix[z, p], ix[z, q]) in eq and (ix[z, u], ix[z, w]) in eq], 2):
                L = [(ix[z, p], ix[z, q]), (ix[z, u], ix[z, w]), (ix[y, p], ix[y, q]), (ix[y, u], ix[y, w])]; no(L, [(ix[p, u], ix[q, w])]); no(L, [(ix[p, w], ix[q, u])])
    if any(not c for c in out): return True
    with Solver(name=solver, bootstrap_with=out) as S: return not S.solve()
def main(nm, N, solver, skip):
    C, R = PAT[nm]; R = float(os.environ.get('RADIUS', R)); lim = float(os.environ.get('LIMIT', 1500)); n = len(C); t0 = time.time(); L = min(math.dist(x, y) for x, y in I.combinations(C, 2))
    assert R < 1/42 and 4*R < L and 2*R/L <= math.sin(math.radians(17.8)); G = symmetries(C); V = np.zeros((1, 0), dtype=np.int8)
    for i in range(n):                                # all size vectors with sum N, entries at most 5, a and b occupied
        V = np.concatenate([np.hstack([V, np.full((len(V), 1), k, dtype=np.int8)]) for k in range(1 if i < 2 else 0, 6)]); s = V.sum(1); V = V[(s <= N) & (s+5*(n-1-i) >= N)]
    if 'far' not in skip:
        for i, j in I.combinations(range(n), 2):
            if math.dist(C[i], C[j]) > 1+2*R: V = V[(V[:, i] == 0) | (V[:, j] == 0)]
    if 'U6' not in skip: V = V[~(((V == 5).sum(1) >= 1) & ((V >= 4).sum(1) >= 2))]
    V = V[np.argsort(-V.max(1), kind='stable')]; nv = len(V); calls = 0; mini = set(); end = 'ALL REFUTED'
    while len(V):
        v = [int(x) for x in V[0]]; calls += 1
        if not refuted(C, R, v, solver, skip): end = 'SATISFIABLE %s' % v; break
        w = list(v)
        for i in sorted(range(n), key=lambda i: v[i]):
            while w[i]:
                w[i] -= 1; calls += 1
                if not refuted(C, R, w, solver, skip): w[i] += 1; break
        for g in G: x = np.array([w[i] for i in g]); mini.add(tuple(x)); V = V[(V < x).any(1)]
        if len(V) and time.time()-t0 > lim: end = 'TIME, %d vectors left' % len(V); break
    print(nm, 'discs', n, 'R', R, 'N', N, solver, 'without', skip, 'vectors', nv, 'solver calls', calls, 'minimal', len(mini), end, '%.0f s' % (time.time()-t0), flush=True); return end == 'ALL REFUTED'
if __name__ == '__main__': sys.exit(0 if main(sys.argv[1], int(sys.argv[2]), sys.argv[3], tuple(sys.argv[4:])) else 1)
