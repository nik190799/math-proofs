# Pruned base tree for x = (9;5,4) at e = 1 (Lo = 12, Ro = 11).  Level k: base = k left tails + all 4 right tails.
# A system is a sorted tuple of point masks (bits 0..k-1 left tails, bits k..k+3 right tails); points are unlabelled,
# so only tail relabellings (S_k x S_4) remain: canon() takes the minimum over them.
import itertools
from collections import Counter
U = 15; KR = 4
def remap(ty, perm):  # perm[old bit] = new bit
    return tuple(sorted(sum(1 << perm[b] for b in range(len(perm)) if (m >> b) & 1) for m in ty))
_P = {}
def perms(k):
    if k not in _P:
        _P[k] = [list(pl) + [k + q for q in pr] for pl in itertools.permutations(range(k)) for pr in itertools.permutations(range(KR))]
    return _P[k]
def canon(ty, k): return min(remap(ty, p) for p in perms(k))
def restrict(ty, k, j):
    """drop left tail j of a level-k system; result is a level-(k-1) system (canonical)."""
    keep = [b for b in range(k + KR) if b != j]; out = []
    for m in ty:
        mm = sum(1 << i for i, b in enumerate(keep) if (m >> b) & 1)
        if mm: out.append(mm)
    return canon(tuple(out), k - 1)
def extensions(ty, k):
    """all level-(k+1) systems obtained by adding one new left tail (distinct from the existing left tails); canonical, deduplicated."""
    # move right bits k..k+3 up to k+1..k+4, new left bit = k
    sh = tuple(sorted((m & ((1 << k) - 1)) | ((m >> k) << (k + 1)) for m in ty))
    cnt = Counter(sh); free = U - len(sh)
    masks = sorted(cnt); sizes = [cnt[m] for m in masks]
    if free: masks = [0] + masks; sizes = [free] + sizes
    out = set()
    def rec(i, left, cur):
        if i == len(sizes):
            if left: return
            new = []
            for m, g, t in zip(masks, sizes, cur):
                new += [m | (1 << k)] * t + ([m] * (g - t) if m else [])
            ty2 = tuple(sorted(new))
            # distinctness of left tails: new tail must differ from each old left tail
            for j in range(k):
                if sum(1 for mm in ty2 if (mm >> j) & 1 and (mm >> k) & 1) == 3: return
            out.add(canon(ty2, k + 1)); return
        for t in range(min(left, sizes[i]) + 1): rec(i + 1, left - t, cur + [t])
    rec(0, 3, []); return out
def check_system(ty, k):
    for b in range(k + KR): assert sum(1 for m in ty if (m >> b) & 1) == 3
    assert len(ty) <= U and all(0 < m < (1 << (k + KR)) for m in ty)
    for side in (range(k), range(k, k + KR)):
        tails = [frozenset(i for i, m in enumerate(ty) if (m >> b) & 1) for b in side]
        assert len(set(tails)) == len(tails)
