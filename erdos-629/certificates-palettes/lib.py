# Shared routines of the verifier (exact arithmetic only; no LP solver is used here).
#
# Conventions.  U = {0,..,u-1}; a set Z of U is an integer bit mask.  A "triple system" is a tuple of
# distinct sorted 3-tuples.  A *law* is a list of masks Z (pairwise distinct) with positive integer weights.
#
#   one-sided law for A      : every Z of the support meets every triple of A;
#   two-sided law for (A, B) : every Z of the support meets every triple of A or contains no triple of B.
#
# For a law with total weight W, M = max over 4-sets S of U of max(weight of Z with Z & S = 0,
# weight of Z with S <= Z); the law certifies the value W / M (a lower bound for 1/p*, see proof.md Sec. 3).
import json, os, subprocess, gzip
from fractions import Fraction
from itertools import combinations
from math import comb, factorial
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'data')


def cb(a, b):
    return comb(a, b) if 0 <= b <= a else 0


def tmask(t):
    m = 0
    for p in t:
        m |= 1 << p
    return m


def triples(u):
    return list(combinations(range(u), 3))


# ---------------------------------------------------------------- classes of triple systems
def _aut_and_iso(E1, E2, count):
    """Number of bijections between the covered point sets of E1 and E2 mapping E1 onto E2
    (count=True), or 1/0 for existence (count=False).  Backtracking with degree pruning."""
    V1 = sorted({p for e in E1 for p in e})
    V2 = sorted({p for e in E2 for p in e})
    if len(V1) != len(V2) or len(E1) != len(E2):
        return 0
    S2 = set(E2)
    deg1 = {v: sum(v in e for e in E1) for v in V1}
    deg2 = {v: sum(v in e for e in E2) for v in V2}
    if sorted(deg1.values()) != sorted(deg2.values()):
        return 0
    order = sorted(V1, key=lambda v: -deg1[v])
    pos = {v: i for i, v in enumerate(order)}
    close = [[] for _ in order]
    for e in E1:
        close[max(pos[x] for x in e)].append(e)
    img = {}
    used = set()
    cnt = [0]

    def rec(i):
        if i == len(order):
            cnt[0] += 1
            return
        v = order[i]
        for w in V2:
            if w in used or deg2[w] != deg1[v]:
                continue
            img[v] = w
            used.add(w)
            if all(tuple(sorted(img[x] for x in e)) in S2 for e in close[i]):
                rec(i + 1)
            used.discard(w)
            if not count and cnt[0]:
                return

    rec(0)
    return cnt[0]


def aut_order(u, E):
    """|Aut(E)| in Sym(U): automorphisms of the covered part times (number of uncovered points)!"""
    k = len({p for e in E for p in e})
    return _aut_and_iso(E, E, True) * factorial(u - k)


def isomorphic(E1, E2):
    return _aut_and_iso(E1, E2, False) > 0


def invariant(E):
    V = sorted({p for e in E for p in e})
    deg = {v: sum(v in e for e in E) for v in V}
    co = {v: tuple(sorted(sum(v in e and w in e for e in E) for w in V if w != v)) for v in V}
    return tuple(sorted((deg[v], co[v]) for v in V))


def check_class_list(u, t, L):
    """Completeness and irredundancy of a list of classes of t distinct triples on u points:
    sum of orbit sizes u!/|Aut| must equal C(C(u,3), t), and no two listed systems are isomorphic.
    Together these show that the list contains exactly one system from each isomorphism class."""
    for E in L:
        assert len(E) == t and len(set(E)) == t and all(len(set(e)) == 3 and max(e) < u for e in E)
    s = sum(Fraction(factorial(u), aut_order(u, E)) for E in L)
    buckets = {}
    for E in L:
        buckets.setdefault(invariant(E), []).append(E)
    dup = 0
    for v in buckets.values():
        for i in range(len(v)):
            for j in range(i + 1, len(v)):
                if isomorphic(v[i], v[j]):
                    dup += 1
    return s == comb(comb(u, 3), t) and dup == 0, s, dup


# ---------------------------------------------------------------- exact evaluation of laws
_S4 = {}


def four_sets(u):
    if u not in _S4:
        _S4[u] = np.array([tmask(S) for S in combinations(range(u), 4)], dtype=np.int64)
    return _S4[u]


def valid_masks(u, A, B):
    """Boolean array over all Z in [0, 2^u): Z meets every A-triple, or (B given) Z contains no B-triple."""
    Z = np.arange(1 << u, dtype=np.int64)
    meet = np.ones(1 << u, bool)
    for a in A:
        meet &= (Z & tmask(a)) != 0
    if B is None:
        return meet
    noin = np.ones(1 << u, bool)
    for b in B:
        m = tmask(b)
        noin &= (Z & m) != m
    return meet | noin


def law_value(u, A, B, zs, ws):
    """Exact certified value W/M of a law (Fraction).  Asserts that the support is valid
    (B=None: one-sided law for A).  Integer arithmetic only (int64 with explicit overflow guard)."""
    zs = np.asarray(zs, dtype=np.int64)
    ws = np.asarray(ws, dtype=np.int64)
    assert len(zs) == len(ws) and len(zs) > 0
    assert (ws > 0).all() and (zs >= 0).all() and (zs < (1 << u)).all()
    assert len(np.unique(zs)) == len(zs), 'repeated set in a law'
    assert int(ws.max()) < 2 ** 40 and len(ws) < 2 ** 20          # all sums below 2^60: exact in int64
    ok = valid_masks(u, A, B)
    assert ok[zs].all(), 'law has an invalid set in its support'
    S = four_sets(u)
    X = S[:, None] & zs[None, :]
    miss = ((X == 0).astype(np.int64) @ ws)
    inside = ((X == S[:, None]).astype(np.int64) @ ws)
    M = int(max(miss.max(), inside.max()))
    return Fraction(int(ws.sum()), M)


def load_laws(name):
    """Laws file pair: name.npz (arrays z, w, off) and name.json (list of descriptors)."""
    z = np.load(os.path.join(DATA, name + '.npz'))
    with gzip.open(os.path.join(DATA, name + '.json.gz'), 'rt') as f:
        desc = json.load(f)
    off, zz, ww = z['off'], z['z'], z['w']          # read each array once
    assert len(off) == len(desc) + 1 and off[0] == 0 and off[-1] == len(zz) == len(ww)
    return [(desc[i], zz[off[i]:off[i + 1]], ww[off[i]:off[i + 1]]) for i in range(len(desc))]


def save_laws(name, items):
    """items: list of (descriptor, zs, ws)."""
    off = [0]
    for _, zs, _ in items:
        off.append(off[-1] + len(zs))
    zall = np.concatenate([np.asarray(z, dtype=np.int64) for _, z, _ in items]) if items else np.zeros(0, np.int64)
    wall = np.concatenate([np.asarray(w, dtype=np.int64) for _, _, w in items]) if items else np.zeros(0, np.int64)
    np.savez_compressed(os.path.join(DATA, name + '.npz'), z=zall, w=wall, off=np.array(off, dtype=np.int64))
    with gzip.open(os.path.join(DATA, name + '.json.gz'), 'wt') as f:
        json.dump([d for d, _, _ in items], f)


def tup(E):
    return tuple(tuple(int(p) for p in e) for e in E)


# ---------------------------------------------------------------- star types and profiles
def k1_ok(n, N, NL, l, r):
    """Cut (K1) for every k: the colour painted blue (resp. red), Z uniform among the k-subsets of U."""
    u = n - 1
    Lo, Ro = NL - l, N - NL - r
    for k in range(u + 1):
        base = Lo * cb(u - 4, k) + Ro * cb(u - 4, k - 4)
        if l * cb(u - 3, k) + base < cb(u, k) or r * cb(u - 3, k - 3) + base < cb(u, k):
            return False
    return True


def level_ok(n, N, NL):
    """Sided level law on the whole palette: Z uniform among the k-subsets of the n colours."""
    return all(NL * cb(n - 4, k) + (N - NL) * cb(n - 4, k - 4) >= cb(n, k) for k in range(n + 1))


def admissible_types(n, N, NL, g):
    """Types (l, r) not excluded by: 3d >= n-1, l <= |L|, r <= |R|, (K1), and N - d >= g[min(l, r)]
    (g: certified lower bounds of the one-sided values on n-1 points; missing entries mean no information)."""
    T = []
    for l in range(NL + 1):
        for r in range(N - NL + 1):
            d = l + r
            if 3 * d < n - 1 or not k1_ok(n, N, NL, l, r):
                continue
            if N - d < g.get(min(l, r), 0):
                continue
            T.append((l, r))
    return T


def realisable(n, N, NL, T):
    """Is there a multiset of n types from T with sum l = 4|L| and sum r = 4|R| ?"""
    reach = {(0, 0)}
    for _ in range(n):
        reach = {(a + l, b + r) for a, b in reach for l, r in T if a + l <= 4 * NL and b + r <= 4 * (N - NL)}
    return (4 * NL, 4 * (N - NL)) in reach


# ---------------------------------------------------------------- C enumerator of right-tail systems
def need_vector(u, Lb, Lr):
    """need_k = C(u,k) - (Lb C(u-4,k) + Lr C(u-4,k-4)), k = 1..u-1 (valid-k-set lemma, proof.md Lemma 3.7)."""
    return [cb(u, k) - (Lb * cb(u - 4, k) + Lr * cb(u - 4, k - 4)) for k in range(1, u)]


def enum_survivors(binary, u, A, s, need):
    """All s-sets B of triples of U (labelled) with A u B covering U and bad_k(A,B) >= need_k for every
    k with need_k > 0."""
    inp = f"{u} {s} {len(A)}\n" + "\n".join(" ".join(map(str, a)) for a in A) + "\n" + \
        " ".join(map(str, need)) + "\n1 0\n"
    out = subprocess.run([binary], input=inp, capture_output=True, text=True, check=True).stdout.split('\n')
    TR = triples(u)
    res = []
    cnt = None
    for line in out:
        if line.startswith('COUNT'):
            cnt = int(line.split()[1])
        elif line.strip():
            res.append(tuple(TR[int(x)] for x in line.split()))
    assert cnt == len(res)
    return res


def bad_count(u, A, B, k):
    """Direct count of k-subsets Z of U that miss some A-triple and contain some B-triple."""
    Am = [tmask(a) for a in A]
    Bm = [tmask(b) for b in B]
    c = 0
    for Z in combinations(range(u), k):
        z = tmask(Z)
        if any(not z & m for m in Am) and any(z & m == m for m in Bm):
            c += 1
    return c
