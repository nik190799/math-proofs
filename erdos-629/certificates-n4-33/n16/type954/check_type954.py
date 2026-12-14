#!/usr/bin/env python3
"""check_type954.py -- exact verifier for type954: no jam at n = 16, N = 32, e = 1 has a colour x of type (9;5,4).
Setting: |L| = 17, |R| = 15, x has 5 left and 4 right lists, Lo = 12, Ro = 11, U = palette - {x} (15 points).
Level-k system = 4 right tails + k left tails of x (point-mask multiset, canonical under tail relabelling, tree.py).
  Level 1 universe C1 = census(1,4) (cells/ext16.census, completeness checked by labelled count).
  C_{k+1} = canonical one-tail extensions of B_k whose k-restrictions all lie in B_k;  B_k = C_k minus certified systems.
A system is certified by a mixed law (mix16.py) with exact E < 1.  The run requires B_5 = {} (x has exactly 5 left tails).
Cross-checks: C1 also equals the extensions of census(0,4); the worst laws are re-evaluated by an independent labelled brute force."""
import os, sys, json, gzip, time, itertools, math
from fractions import Fraction as Fr
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import mix16, tree, ext16
A = (5, 4, 12, 11)
def chk(arg):
    L, k = arg
    return tuple(L['types']), mix16.exact(L, k, 4, *A)
def brute(L, k):
    """independent evaluation: labelled points, explicit tails/3-sets/4-sets."""
    ty = list(L['types']); masks, sizes = L['masks'], L['sizes']
    # label points: group i gets consecutive labels
    lab = []; pts = 0
    for g in sizes: lab.append(list(range(pts, pts + g))); pts += g
    assert pts == 15
    tails = [frozenset(p for i, m in enumerate(masks) if (m >> j) & 1 for p in lab[i]) for j in range(k + 4)]
    D = sum(r[-1] for r in L['rows'])
    def pr_miss(Sset, s):   # Pr[Sset cap Z = 0] for row profile s
        v = Fr(1)
        for i, g in enumerate(sizes):
            a = len(Sset & set(lab[i])); v *= Fr(math.comb(g - a, s[i]), math.comb(g, s[i]))
        return v
    def pr_in(Sset, s):     # Pr[Sset in Z]
        v = Fr(1)
        for i, g in enumerate(sizes):
            a = len(Sset & set(lab[i])); v *= Fr(math.comb(g - a, s[i] - a), math.comb(g, s[i])) if s[i] >= a else 0
        return v
    rows = [(r[0], r[1:-1], Fr(r[-1], D)) for r in L['rows']]
    F4 = [frozenset(c) for c in itertools.combinations(range(15), 4)]; F3 = [frozenset(c) for c in itertools.combinations(range(15), 3)]
    pout = max(sum(w * pr_miss(S, s) for b, s, w in rows) for S in F4)
    pin = max(sum(w * pr_in(S, s) for b, s, w in rows) for S in F4)
    m3 = max(sum(w * pr_miss(S, s) for b, s, w in rows if b == 0) for S in F3) if k < 5 else 0
    E = 12 * pout + 11 * pin + (5 - k) * m3
    for j in range(k): E += sum(w * pr_miss(tails[j], s) for b, s, w in rows if b == 0)
    for j in range(k, k + 4): E += sum(w * pr_in(tails[j], s) for b, s, w in rows if b == 1)
    return E
def main():
    t0 = time.time()
    C = set(tree.canon(t, 1) for t in ext16.census(1, 4))          # census(1,4) is count-checked inside ext16.census
    X = set()
    for t in ext16.census(0, 4): X |= tree.extensions(t, 0)
    assert X == C and len(C) == 1791
    print(f'level 1 universe: {len(C)} systems (census count-checked; equals extensions of census(0,4)) ({time.time()-t0:.0f} s)', flush=True)
    worst_all = []
    P = Pool(4)
    for k in range(1, 6):
        laws = []
        for fn in sorted(os.listdir(os.path.join(HERE, 'certs'))):
            if fn.startswith(f'level{k}') and fn.endswith('.json.gz'):
                J = json.load(gzip.open(os.path.join(HERE, 'certs', fn), 'rt')); assert J['k'] == k; laws += J['laws']
        for L in laws:
            ty = tuple(L['types']); tree.check_system(ty, k)
            assert ty in C, 'law for a system outside the universe'
        assert len({tuple(L['types']) for L in laws}) == len(laws), 'duplicate law'
        res = P.map(chk, [(L, k) for L in laws], chunksize=4)
        for ty, E in res: assert E < 1, ('FAIL', k, ty, float(E))
        cert = {ty for ty, _ in res}
        B = C - cert
        w = max((E for _, E in res), default=Fr(0))
        if res: worst_all.append((w, k, [L for L in laws if tuple(L['types']) == max(res, key=lambda z: z[1])[0]][0]))
        print(f'level {k}: universe {len(C)}, certified {len(cert)}, worst exact E = {float(w):.6f}, uncertified {len(B)} ({time.time()-t0:.0f} s)', flush=True)
        if not B: break
        assert k < 5, 'level 5 not fully certified'
        N = set()
        for t in B:
            for t2 in tree.extensions(t, k):
                if all(tree.restrict(t2, k + 1, j) in B for j in range(k + 1)): N.add(t2)
        C = N
    assert not B
    P.close()
    for w, k, L in worst_all:
        Eb = brute(L, k); assert Eb == w, ('brute mismatch', k)
        print(f'  brute force agrees on the worst law of level {k}: {float(Eb):.6f}', flush=True)
    print(f'ALL CHECKS PASSED: no jam at n = 16, e = 1 has a colour of type (9;5,4) ({time.time()-t0:.0f} s)')
if __name__ == '__main__':
    main()
