# Palette 22 (proof.md Sec. 5): every family of 39 four-sets on 22 points that covers every pair, in which
# one pair (a, b) is covered four times and every other pair exactly once, has a blocking set.
# Points: 0..11 = P (cell (i,j), i != j, of a 4x4 grid; row i = an a-triple, column j = a b-triple),
#         12..19 = Q (the pairs {12,13},{14,15},{16,17},{18,19}), 20 = a, 21 = b.
import itertools, os, subprocess, time
import numpy as np

DLX = os.path.join('/tmp', 'palette_cert_dlx')
CELL = {}
RC = {}
k = 0
for i in range(4):
    for j in range(4):
        if i != j:
            CELL[i, j] = k
            RC[k] = (i, j)
            k += 1
A_, B_ = 20, 21


def frame():
    F = []
    for i in range(4):
        F.append(frozenset([A_] + [CELL[i, j] for j in range(4) if j != i]))      # a + row i
        F.append(frozenset([B_] + [CELL[j, i] for j in range(4) if j != i]))      # b + column i
        F.append(frozenset([A_, B_, 12 + 2 * i, 13 + 2 * i]))
    return set(F)


def allowed_adj():
    """Pairs of P u Q not covered by the frame (they must be covered exactly once by the other 27 lists)."""
    adj = [set(range(20)) - {x} for x in range(20)]
    for x in range(12):
        for y in range(12):
            if x != y and (RC[x][0] == RC[y][0] or RC[x][1] == RC[y][1]):
                adj[x].discard(y)
    for q in range(12, 20, 2):
        adj[q].discard(q + 1)
        adj[q + 1].discard(q)
    return adj


def frame_group(fix0):
    """Permutations of the 22 points built from (S_4 on grid indices) x (transpose, swapping a and b) x
    (S_4 and flips on the four Q-pairs); with fix0, only those fixing point 0.  Each is checked to map
    the frame onto itself."""
    G = []
    F = frame()
    for s in itertools.permutations(range(4)):
        for tr in (0, 1):
            f = {CELL[i, j]: (CELL[s[j], s[i]] if tr else CELL[s[i], s[j]]) for (i, j) in CELL}
            if fix0 and f[0] != 0:
                continue
            f[A_], f[B_] = (B_, A_) if tr else (A_, B_)
            for t in itertools.permutations(range(4)):
                for fl in itertools.product((0, 1), repeat=4):
                    h = dict(f)
                    h.update({12 + 2 * i + e: 12 + 2 * t[i] + (e ^ fl[i]) for i in range(4) for e in (0, 1)})
                    g = [h[x] for x in range(22)]
                    G.append(g)
    for g in G:
        assert sorted(g) == list(range(22))
        assert {frozenset(g[x] for x in L) for L in F} == F
        if fix0:
            assert g[0] == 0
    assert len(set(map(tuple, G))) == len(G)
    return G


def root_orbits():
    adj = allowed_adj()

    def parts(Nb):
        if not Nb:
            yield []
            return
        x = min(Nb)
        for w in sorted(Nb & adj[x]):
            for y in sorted(Nb & adj[x] & adj[w]):
                if y > w:
                    for rest in parts(Nb - {x, w, y}):
                        yield [(x, w, y)] + rest

    allp = [frozenset(frozenset(t) for t in p) for p in parts(set(adj[0]))]
    G0 = frame_group(True)
    seen = set()
    reps = []
    for p in allp:
        if p in seen:
            continue
        orb = {frozenset(frozenset(g[x] for x in t) for t in p) for g in G0}
        assert orb <= set(allp)
        seen |= orb
        reps.append((p, len(orb)))
    assert sum(n for _, n in reps) == len(allp)
    return allp, G0, reps


def pts(m):
    return [i for i in range(22) if m >> i & 1]


def check_completion(s):
    assert len(s) == 39 and len(set(s)) == 39 and all(len(pts(m)) == 4 for m in s)
    mult = {}
    for m in s:
        for p in itertools.combinations(pts(m), 2):
            mult[p] = mult.get(p, 0) + 1
    assert len(mult) == 231 and mult[(20, 21)] == 4 and all(v == 1 for p, v in mult.items() if p != (20, 21))
    assert {frozenset(pts(m)) for m in s} >= frame()


def blocking_sets(s):
    T = np.arange(1 << 22, dtype=np.uint32)
    ok = np.ones(1 << 22, dtype=bool)
    for m in s:
        x = T & np.uint32(m)
        ok &= (x != 0) & (x != np.uint32(m))
    return np.flatnonzero(ok)


APPENDIX = [(1,5,7,9),(2,4,6,10),(0,3,8,11),(0,4,12,14),(7,11,13,14),(8,9,12,15),(2,3,13,15),(6,11,12,16),
            (0,5,13,16),(2,9,14,16),(1,10,15,16),(1,3,12,17),(8,10,13,17),(5,6,14,17),(4,7,15,17),(5,10,12,18),
            (4,9,13,18),(1,8,14,18),(0,6,15,18),(3,7,16,18),(2,11,17,18),(2,7,12,19),(1,6,13,19),(3,10,14,19),
            (5,11,15,19),(4,8,16,19),(0,9,17,19),(0,1,2,20),(3,4,5,20),(6,7,8,20),(9,10,11,20),(2,5,8,21),
            (3,6,9,21),(0,7,10,21),(1,4,11,21),(12,13,20,21),(14,15,20,21),(16,17,20,21),(18,19,20,21)]
APPENDIX_T = (0, 2, 4, 5, 7, 8, 9, 10, 12, 13, 20)


def run(log=print):
    t0 = time.time()
    app = tuple(sorted(sum(1 << p for p in L) for L in APPENDIX))
    check_completion(app)
    T = set(APPENDIX_T)
    assert all(0 < len(T & set(L)) < 4 for L in APPENDIX)
    log('   appendix covering: checked, and the listed T meets every list and contains none')
    allp, G0, reps = root_orbits()
    log(f'   root neighbourhoods of point 0: {len(allp)}; stabiliser of 0 in the frame group: {len(G0)} '
        f'elements (each checked); orbits: {len(reps)} (orbit sizes sum to {sum(n for _, n in reps)})')
    sols = []
    for p, _ in reps:
        masks = ['%x' % ((1 << 0) | sum(1 << x for x in t)) for t in sorted(p, key=min)]
        out = f'/tmp/palette_cert_dlx_out.txt'
        r = subprocess.run([DLX, '2', '0', '0', out] + masks, capture_output=True, text=True, check=True)
        assert r.stdout.startswith('DONE'), r.stdout
        with open(out) as f:
            for line in f:
                if line.strip():
                    sols.append(tuple(sorted(int(x, 16) for x in line.split())))
        nsol = int(r.stdout.split('solutions')[1].split(',')[0])
        assert nsol == sum(1 for _ in open(out) if _.strip())
    log(f'   exact-cover search over all {len(reps)} root orbits: {len(sols)} completions found')
    ok = True
    for s in sols:
        check_completion(s)
        B = blocking_sets(s)
        ex = pts(int(B[0])) if len(B) else None
        log(f'   completion: covering checked; blocking sets {len(B)} of 2^22; example {ex}')
        ok &= len(B) > 0
    # isomorphism (not needed for the theorem): all completions lie in one orbit of the frame group
    G = frame_group(False)
    orbs = set()
    cls = 0
    for s in sols:
        if s in orbs:
            continue
        cls += 1
        orbs |= {tuple(sorted(sum(1 << g[i] for i in pts(m)) for m in s)) for g in G}
    log(f'   (remark) completions fall into {cls} isomorphism class(es); frame group order {len(G)}, '
        f'orbit size {len(orbs)}; appendix covering in this orbit: {app in orbs}  [{time.time() - t0:.0f}s]')
    return ok and len(sols) > 0, sols
