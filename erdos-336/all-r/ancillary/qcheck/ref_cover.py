# Independent reference for the cover form (own code, written from the definition of the cover form):
#   C(F) = sum_F b + M + ceil((M+r)/n),  M = max over residues mod n of the least sub-multiset sum of F in that residue
#   (F must meet every residue; empty sum = 0 counts for residue 0).
# Least sums are computed by DIRECT ENUMERATION of all count vectors (numpy broadcasting), never by the
# min-plus DP the engines use; optima over count boxes use per-residue prefix-minimum arrays.
import numpy as np, math
INF = np.iinfo(np.int64).max // 4

def least_reps(n, fam):
    """fam = [(d, c)]: c copies of d. Returns array of least sums per residue (INF if unreachable)."""
    S = np.zeros(1, dtype=np.int64)
    for d, c in fam:
        S = (S[:, None] + d * np.arange(c + 1, dtype=np.int64)[None, :]).ravel()
    out = np.full(n, INF, dtype=np.int64)
    np.minimum.at(out, S % n, S)
    return out

def fam_cost(n, r, fam, bm):
    if any(d not in bm for d, c in fam): return None
    a = least_reps(n, fam)
    if a.max() >= INF: return None
    M = int(a.max()); sb = sum(c * bm[d] for d, c in fam)
    return sb + M + -(-(M + r) // n)

def box_M(n, vals, caps):
    """M over the count box a_i in [0, caps_i] for every sub-box corner: returns array Mx[a1..ak] =
    max_t min{ sum a'_i v_i : a' <= a, residue t }   (INF where some residue is missed)."""
    grids = np.meshgrid(*[np.arange(c + 1, dtype=np.int64) for c in caps], indexing='ij')
    V = sum(g * v for g, v in zip(grids, vals)); R = V % n
    Mx = np.zeros(V.shape, dtype=np.int64)
    for t in range(n):
        W = np.where(R == t, V, INF)
        for ax in range(W.ndim): W = np.minimum.accumulate(W, axis=ax)
        np.maximum(Mx, W, out=Mx)
    return grids, Mx

def costs_box(n, r, vals, bots, caps):
    grids, Mx = box_M(n, vals, caps)
    sb = sum(g * b for g, b in zip(grids, bots))
    C = np.where(Mx >= INF, INF, sb + Mx + (Mx + r + n - 1) // n)
    return grids, C

def best_pairs(n, r, key, mode):
    """mode 'e80': singles + pairs, x+y<=n.  mode 'q77qp': pairs x,y in [0,n-1] (+ single if K==1).
       mode 'q77cs0': singles (n-1 copies, coprime) + pairs x,y in [1,n-1]."""
    best = INF
    K = len(key)
    if mode in ('e80', 'q77cs0') or (mode == 'q77qp' and K == 1):
        for d, b in key:
            if math.gcd(d % n, n) == 1:
                M = (n - 1) * d; best = min(best, (n - 1) * b + M + -(-(M + r) // n))
    for i in range(K):
        for j in range(i + 1, K):
            (p, bp), (q, bq) = key[i], key[j]
            cap = n if mode == 'e80' else n - 1
            (gx, gy), C = costs_box(n, r, [p, q], [bp, bq], [cap, cap])
            if mode == 'e80': C = np.where(gx + gy <= n, C, INF)
            if mode == 'q77cs0': C = np.where((gx >= 1) & (gy >= 1), C, INF)
            best = min(best, int(C.min()))
    return best

def best_pairfill(n, r, key, zmax=2):
    best = INF; K = len(key)
    for i in range(K):
        for j in range(K):
            if i == j: continue
            for k in range(K):
                if k in (i, j): continue
                (p, bp), (q, bq), (s, bs) = key[i], key[j], key[k]
                (gx, gy, gz), C = costs_box(n, r, [p, q, s], [bp, bq, bs], [n - 1, n - 1, zmax])
                C = np.where((gx >= 1) & (gy >= 1) & (gz >= 1), C, INF)
                best = min(best, int(C.min()))
    return best

def best_triples(n, r, key):
    best = INF; K = len(key)
    for i in range(K):
        for j in range(i + 1, K):
            for k in range(j + 1, K):
                (p, bp), (q, bq), (s, bs) = key[i], key[j], key[k]
                (gx, gy, gz), C = costs_box(n, r, [p, q, s], [bp, bq, bs], [n - 1] * 3)
                C = np.where((gx >= 1) & (gy >= 1) & (gz >= 1), C, INF)
                best = min(best, int(C.min()))
    return best

def parse_fam(desc):
    w = desc.split()[1:]
    return [(int(x.split('x')[0]), int(x.split('x')[1])) for x in w]
