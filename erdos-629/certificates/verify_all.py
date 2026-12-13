#!/usr/bin/env python3
"""verify_all.py -- exact re-check of every certificate used in the proof of n(4) >= 32, palettes n = 13..19.

Run:  python3 verify_all.py [number_of_processes, default 4]      (from any directory; reads the files next to it)

Conventions.  T = set of red colours.  A left list fails iff it misses T, a right list fails iff it lies inside T.
A LAW is a probability distribution on paintings under which no protected (core) list ever fails; p(law) is the
maximum over ALL 4-subsets S of the unprotected colours U of max(Pr[S inside T], Pr[S misses T]).
A cell is CERTIFIED iff (number of outside lists allowed) * p < 1, compared in exact integer arithmetic.

What is checked, per palette (see proof.md for why this is the complete case list):
  * the census of configurations is regenerated here (Burnside counts / direct enumeration, no file trusted)
    and every class is matched to exactly one law;
  * every law is a genuine probability law supported on protected paintings (checked from the definition);
  * p is computed exactly and N_out * p < 1.

Arithmetic: Python integers and Fractions.  numpy int64 is used only for sums of NON-NEGATIVE integers whose grand
total is asserted < 2^62 (so no partial sum can overflow), and for bit operations / counting.
"""
import sys, os, json, itertools, math, time
from fractions import Fraction as Fr
from collections import defaultdict
from multiprocessing import Pool
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
LIM = 1 << 62
PC16 = np.array([bin(i).count('1') for i in range(1 << 16)], dtype=np.int64)


def popc(a):
    return PC16[a & 0xFFFF] + PC16[(a >> 16) & 0xFFFF]


def bits(m):
    return [i for i in range(m.bit_length()) if (m >> i) & 1]


# ============================================================================================================
# 1.  CENSUS TOOLS (independent of all law files)
# ============================================================================================================
def group_perms(d, a):
    """S_a x S_(d-a) acting on tail indices 0..d-1 (left tails first)."""
    return [pl + pr for pl in itertools.permutations(range(a)) for pr in itertools.permutations(range(a, d))]


def act(perm, m):
    r = 0
    j = 0
    while m:
        if m & 1:
            r |= 1 << perm[j]
        m >>= 1
        j += 1
    return r


def canon_types(types, d, a, _cache={}):
    """canonical form of a multiset of point types (tail-incidence masks) under S_a x S_(d-a)."""
    key = (d, a)
    if key not in _cache:
        _cache[key] = [[act(p, m) for m in range(1 << d)] for p in group_perms(d, a)]
    return min(tuple(sorted(tab[m] for m in types)) for tab in _cache[key])


def cycle_type(perm, lo, hi):
    seen = set()
    ct = []
    for i in range(lo, hi):
        if i in seen:
            continue
        n = 0
        x = i
        while x not in seen:
            seen.add(x)
            x = perm[x]
            n += 1
        ct.append(n)
    return tuple(sorted(ct))


def burnside_star_classes(d, a, U, disjoint_left=False):
    """Number of orbits, under S_a x S_(d-a), of multisets of U NONZERO point types on d tails in which every tail
    occurs in exactly 3 types (= stars of d triples covering U points, repeated triples allowed).
    disjoint_left: additionally no type lies in two left tails (left tails pairwise disjoint).
    Burnside: #orbits = (1/|G|) sum_g #fixed multisets; a multiset is fixed by g iff its multiplicity is constant on
    the orbits of <g> on types; counted by a dynamic programme over these orbits.  Elements with the same cycle
    types have the same count (conjugate), which is cached.  Returns (orbits, total number of multisets)."""
    def allowed(m):
        if m == 0:
            return False
        if disjoint_left and bin(m & ((1 << a) - 1)).count('1') > 1:
            return False
        return True
    G = group_perms(d, a)
    cache = {}
    tot = 0
    ident = None
    for g in G:
        ck = (cycle_type(g, 0, a), cycle_type(g, a, d))
        if ck not in cache:
            seen = set()
            orbits = []
            for m in range(1, 1 << d):
                if m in seen or not allowed(m):
                    continue
                orb = []
                x = m
                while x not in orb:
                    orb.append(x)
                    x = act(g, x)
                seen.update(orb)
                orbits.append(orb)
            st = {((0,) * d, 0): 1}
            for orb in orbits:
                use = [sum((m >> j) & 1 for m in orb) for j in range(d)]
                sz = len(orb)
                new = defaultdict(int)
                for (u, pts), c in st.items():
                    k = 0
                    while True:
                        pp = pts + k * sz
                        if pp > U:
                            break
                        uu = tuple(u[j] + k * use[j] for j in range(d))
                        if max(uu) > 3:
                            break
                        new[(uu, pp)] += c
                        k += 1
                st = new
            cache[ck] = st.get(((3,) * d, U), 0)
        f = cache[ck]
        tot += f
        if list(g) == list(range(d)):
            ident = f
    assert tot % len(G) == 0
    return tot // len(G), ident


def nobit_classes(k, U):
    """All classes of k DISTINCT triples inside a U-set (union may be smaller than U), up to S_k: direct enumeration
    of atom vectors (number of points for each nonempty set of tails).  Returns set of canonical type tuples."""
    if k == 0:
        return {()}
    masks = list(range(1, 1 << k))
    out = set()
    v = {m: 0 for m in masks}
    load = [0] * k

    def rec(i):
        if i == len(masks):
            if any(l != 3 for l in load) or sum(v.values()) > U:
                return
            for j in range(k):
                for jj in range(j + 1, k):
                    if not any(v[m] for m in masks if ((m >> j) & 1) != ((m >> jj) & 1)):
                        return          # tails j and jj coincide
            ty = [m for m in masks for _ in range(v[m])]
            out.add(canon_types(ty, k, k))
            return
        m = masks[i]
        mx = min(3 - load[j] for j in range(k) if (m >> j) & 1)
        for c in range(mx + 1):
            v[m] = c
            for j in range(k):
                if (m >> j) & 1:
                    load[j] += c
            rec(i + 1)
            for j in range(k):
                if (m >> j) & 1:
                    load[j] -= c
        v[m] = 0
    rec(0)
    return out


def matrix_classes(rs, nperm):
    """All k x k non-negative integer matrices with row sums = column sums = rs; orbits under permutations of the
    first nperm rows, of the first nperm columns, and transposition.  Returns (dict matrix -> orbit id, #orbits)."""
    k = len(rs)
    allm = []
    M = [[0] * k for _ in range(k)]
    colrem = list(rs)

    def rec(i, j, rowrem):
        if i == k:
            if not any(colrem):
                allm.append(tuple(tuple(r) for r in M))
            return
        if j == k - 1:
            if rowrem <= colrem[j]:
                M[i][j] = rowrem
                colrem[j] -= rowrem
                rec(i + 1, 0, rs[i + 1] if i + 1 < k else 0)
                colrem[j] += rowrem
            return
        for val in range(min(rowrem, colrem[j]) + 1):
            M[i][j] = val
            colrem[j] -= val
            rec(i, j + 1, rowrem - val)
            colrem[j] += val
    rec(0, 0, rs[0])
    S = set(allm)
    assert len(S) == len(allm)
    perms = [p + tuple(range(nperm, k)) for p in itertools.permutations(range(nperm))]
    seen = {}
    n = 0
    for Mx in allm:
        if Mx in seen:
            continue
        for N in (Mx, tuple(zip(*Mx))):
            for p in perms:
                rows = [N[p[i]] for i in range(k)]
                for q in perms:
                    seen[tuple(tuple(r[q[j]] for j in range(k)) for r in rows)] = n
        n += 1
    assert set(seen) == S          # orbits stay inside the set and exhaust it
    return seen, n, len(allm)


# ============================================================================================================
# 2.  ONE-STAR "GROUP" LAWS (json; palettes 13-16).  Pure Python integers.
#     Points are split into groups (points with the same type); a row (b; s_1..s_G; w) means: with probability
#     w/D, x in T iff b = 1 and T cap U = independent uniform s_i-subsets of the groups.
# ============================================================================================================
def check_group_law(law, U, d, a, bit):
    """d tails, the first a are left.  bit=False: x is never red (b = 0), only left tails are modelled (d == a).
    Returns (canonical types of the modelled tails, p as Fraction)."""
    sizes = list(law['sizes'])
    masks = list(law['masks'])
    D = law['D']
    G = len(sizes)
    assert len(masks) == G and len(set(masks)) == G and sum(sizes) == U and all(s >= 1 for s in sizes)
    assert all(0 <= m < (1 << d) for m in masks)
    if bit:
        assert all(m != 0 for m in masks), 'tails must cover U'
    else:
        assert d == a
    grp = []
    pt = 0
    for g in sizes:
        grp.append(list(range(pt, pt + g)))
        pt += g
    tails = []
    for j in range(d):
        t = 0
        for pts, m in zip(grp, masks):
            if (m >> j) & 1:
                for x in pts:
                    t |= 1 << x
        assert bin(t).count('1') == 3, 'tail is not a triple'
        tails.append(t)
    left, right = tails[:a], tails[a:]
    if not bit:
        assert len(set(left)) == len(left), 'left tails must be distinct'
    rows = law['rows']
    assert all(type(w) is int and w > 0 for _, w in rows) and sum(w for _, w in rows) == D
    parsed = []
    for r, w in rows:
        r = list(r)
        if bit:
            b, s = r[0], r[1:]
            assert b in (0, 1)
        else:
            b, s = 0, r
        assert len(s) == G and all(type(si) is int and 0 <= si <= gi for si, gi in zip(s, sizes))
        parsed.append((b, tuple(s), w))
    assert len(set((b, s) for b, s, w in parsed)) == len(parsed), 'duplicate row'
    dens = [math.prod(math.comb(g, si) for g, si in zip(sizes, s)) for b, s, w in parsed]
    M = 1
    for x in dens:
        M = math.lcm(M, x)
    # mass per painting: (b, T) with count vector s gets w * M / prod C(g_i, s_i)   (total M * D)
    tab = [dict(), dict()]
    for (b, s, w), den in zip(parsed, dens):
        code = sum(si << (4 * i) for i, si in enumerate(s))
        tab[b][code] = w * (M // den)
    # additive count-vector code of T
    half = (U + 1) // 2
    unit = [0] * U
    for i, pts in enumerate(grp):
        for x in pts:
            unit[x] = 1 << (4 * i)
    lo = [0] * (1 << half)
    for m in range(1, 1 << half):
        low = m & -m
        lo[m] = lo[m ^ low] + unit[low.bit_length() - 1]
    hi = [0] * (1 << (U - half))
    for m in range(1, 1 << (U - half)):
        low = m & -m
        hi[m] = hi[m ^ low] + unit[half + low.bit_length() - 1]
    f = [0] * (1 << U)
    lmask = (1 << half) - 1
    t0, t1 = tab
    for T in range(1 << U):
        c = lo[T & lmask] + hi[T >> half]
        m0 = t0.get(c, 0)
        m1 = t1.get(c, 0)
        if m0:      # x blue: right star lists cannot be inside T; left star list fails iff its tail misses T
            for t in left:
                assert T & t, 'left star list fails'
        if m1:      # x red: left star lists are met; right star list fails iff its tail is inside T
            for t in right:
                assert (T & t) != t, 'right star list fails'
        f[T] = m0 + m1
    total = M * D
    assert sum(f) == total, 'law is not a probability law'
    full = (1 << U) - 1
    sup = f[:]
    sub = f
    for i in range(U):
        b = 1 << i
        for m in range(1 << U):
            if m & b:
                sub[m] += sub[m ^ b]
            else:
                sup[m] += sup[m | b]
    assert sup[0] == total and sub[full] == total
    worst = 0
    for c in itertools.combinations(range(U), 4):
        S = sum(1 << y for y in c)
        if sup[S] > worst:
            worst = sup[S]
        if sub[full ^ S] > worst:
            worst = sub[full ^ S]
    types = [m for m, g in zip(masks, sizes) for _ in range(g) if m]
    return canon_types(types, d, a), Fr(worst, total)


def task_group(path, U, d, a, bit, lo=0, hi=None):
    laws = json.load(open(os.path.join(HERE, path)))[lo:hi]
    res = []
    for law in laws:
        if bit:
            assert (law['d'], law['a']) == (d, a) and law['q'] == U + 1
            res.append((d, a) + check_group_law(law, U, d, a, True))
        else:
            k = law['k']
            assert law['q'] == U + 1
            res.append((k, k) + check_group_law(law, U, k, k, False))
    return res


# ============================================================================================================
# 3.  ONE-STAR "KEY" LAWS (text; palette 16 case d=7 a=3, palette 17).  numpy int64 with overflow guard.
#     A row (b, size, sorted left meets, sorted right meets, mass) gives that integer mass to EVERY pair (b, Z),
#     Z subset of U, with |Z| = size and the stated sorted intersection sizes with the left / right tails.
# ============================================================================================================
_ARR = {}


def arrs(U):
    if U not in _ARR:
        Z = np.arange(1 << U, dtype=np.int64)
        S4 = np.array([sum(1 << i for i in c) for c in itertools.combinations(range(U), 4)], dtype=np.int64)
        _ARR[U] = (Z, popc(Z), S4)
    return _ARR[U]


def zeta_super(f, U):
    g = f.copy()
    for i in range(U):
        v = g.reshape(-1, 2, 1 << i)
        v[:, 0, :] += v[:, 1, :]
    return g


def zeta_sub(f, U):
    g = f.copy()
    for i in range(U):
        v = g.reshape(-1, 2, 1 << i)
        v[:, 1, :] += v[:, 0, :]
    return g


def check_key_law(U, types, d, a, rows, cover, allow_b1):
    """Returns (worst numerator, total mass) as Python ints; p = worst / total."""
    Z, PC, S4 = arrs(U)
    full = (1 << U) - 1
    assert len(types) == U and all(0 <= m < (1 << d) for m in types)
    tails = [sum(1 << p for p in range(U) if (types[p] >> j) & 1) for j in range(d)]
    assert all(bin(t).count('1') == 3 for t in tails), 'tail is not a triple'
    if cover:
        assert all(m != 0 for m in types), 'tails must cover U'
    law = {}
    for row in rows:
        assert len(row) == d + 3
        b, size, l, r, n = row[0], row[1], row[2:2 + a], row[2 + a:2 + d], row[-1]
        assert b in (0, 1) and (allow_b1 or b == 0) and 0 < n < (1 << 40) and 0 <= size <= U
        assert list(l) == sorted(l) and list(r) == sorted(r) and all(0 <= x <= 3 for x in l + r)
        c = b
        for x in (size,) + tuple(l) + tuple(r):
            c = c * 32 + x
        assert c not in law, 'duplicate row'
        law[c] = n
    meets = [PC[Z & t] for t in tails]
    base = PC.copy()
    if a:
        Lm = np.sort(np.stack(meets[:a], 1), 1)
        for k in range(a):
            base = base * 32 + Lm[:, k]
    if d > a:
        Rm = np.sort(np.stack(meets[a:], 1), 1)
        for k in range(d - a):
            base = base * 32 + Rm[:, k]
    codes = np.array(sorted(law), dtype=np.int64)
    vals = np.array([law[c] for c in sorted(law)], dtype=np.int64)
    used = np.zeros(len(codes), dtype=bool)
    mass = []
    for b in (0, 1):
        cb = base + b * 32 ** (d + 1)
        idx = np.searchsorted(codes, cb)
        idx[idx >= len(codes)] = 0
        hit = codes[idx] == cb
        used[idx[hit]] = True
        mass.append(np.where(hit, vals[idx], 0))
    assert used.all(), 'row matching no painting'
    valid0 = np.ones(1 << U, bool)          # x blue: every left tail met
    for t in tails[:a]:
        valid0 &= (Z & t) != 0
    valid1 = np.ones(1 << U, bool)          # x red: no right tail inside Z
    for t in tails[a:]:
        valid1 &= (Z & t) != t
    assert not ((mass[0] > 0) & ~valid0).any(), 'left star list fails'
    assert not ((mass[1] > 0) & ~valid1).any(), 'right star list fails'
    f = mass[0] + mass[1]                    # each term < 2^40, no overflow
    nz = f[f > 0]
    total = sum(int(x) for x in nz)
    assert 0 < total < LIM
    sup = zeta_super(f, U)                   # partial sums are sums of distinct f-values: <= total < 2^62
    sub = zeta_sub(f, U)
    assert int(sup[0]) == total and int(sub[full]) == total
    worst = max(int(sup[S4].max()), int(sub[full ^ S4].max()))
    return worst, total


def slow_key_law(U, types, d, a, rows):
    """Pure-Python cross-check of check_key_law (sets of points, Fractions, no numpy, no transforms)."""
    tails = [frozenset(p for p in range(U) if (types[p] >> j) & 1) for j in range(d)]
    law = {tuple(r[:-1]): r[-1] for r in rows}
    ins = defaultdict(int)
    mis = defaultdict(int)
    total = 0
    subsets4 = list(itertools.combinations(range(U), 4))
    for Zm in range(1 << U):
        Zs = frozenset(bits(Zm))
        meet = [len(Zs & t) for t in tails]
        w = 0
        for b in (0, 1):
            key = (b, len(Zs)) + tuple(sorted(meet[:a])) + tuple(sorted(meet[a:]))
            if key in law:
                if b == 0:
                    assert all(meet[j] >= 1 for j in range(a))
                else:
                    assert all(meet[j] <= 2 for j in range(a, d))
                w += law[key]
        if w:
            total += w
            inside = sorted(Zs)
            outside = [p for p in range(U) if p not in Zs]
            for S in itertools.combinations(inside, 4):
                ins[S] += w
            for S in itertools.combinations(outside, 4):
                mis[S] += w
    worst = max(max(ins.values(), default=0), max(mis.values(), default=0))
    return worst, total


def parse_key_line(line, with_header):
    parts = [s.strip() for s in line.split('|')]
    if with_header:
        hdr = tuple(map(int, parts[0].split()))
        parts = parts[1:]
    else:
        hdr = None
    types = tuple(map(int, parts[0].split()))
    rows = [tuple(map(int, r.split())) for r in parts[1].split(';') if r.strip()]
    return hdr, types, rows


def task_key(path, U, d, a, cover, allow_b1, with_header, hdr_expect, part, nparts):
    res = []
    with open(os.path.join(HERE, path)) as fh:
        for i, line in enumerate(fh):
            if not line.strip() or i % nparts != part:
                continue
            hdr, types, rows = parse_key_line(line, with_header)
            if with_header:
                assert hdr == hdr_expect, (hdr, hdr_expect)
            worst, total = check_key_law(U, types, d, a, rows, cover, allow_b1)
            res.append((canon_types([m for m in types if m], d, a), worst, total, i))
    return res


def task_key_slow(path, U, d, a, with_header, lineno):
    with open(os.path.join(HERE, path)) as fh:
        for i, line in enumerate(fh):
            if i == lineno:
                hdr, types, rows = parse_key_line(line, with_header)
                return slow_key_law(U, types, d, a, rows)


# ============================================================================================================
# 4.  TWO-STAR LAWS (palettes 16 [two colours of degree 5], 18, 19).
#     Core: shared lists {x,y}+pair, lists {x}+block (rows of the pattern), lists {y}+block (columns).
#     Z subset of U is VALID iff for some bits (x red?, y red?) every core list meets T and is not inside T
#     (then no core list fails whatever its side).  A law line names a class (a key) and a weight w; the class is
#     the set of all VALID Z with that key; it gets probability w / sum(w), uniform inside the class.
# ============================================================================================================
def check_twostar(M, npairs, mode, entries):
    """M: k x k pattern; rows = x-blocks, columns = y-blocks; npairs shared pairs.  entries: list of (key, w) with
    key = (size, items_shared, items_x, items_y), item = (block length, |Z cap block|); in mode 'S' each item tuple
    is a sorted multiset, in mode 'U' it is in block order.  Returns (worst, total) Python ints."""
    k = len(M)
    pairs = [[2 * i, 2 * i + 1] for i in range(npairs)]
    c = 2 * npairs
    A = [[] for _ in range(k)]
    B = [[] for _ in range(k)]
    for i in range(k):
        for j in range(k):
            for _ in range(M[i][j]):
                A[i].append(c)
                B[j].append(c)
                c += 1
    nU = c
    msk = lambda l: sum(1 << e for e in l)
    Z, PC, S4 = arrs(nU)
    core = [(msk(p), 1, 1) for p in pairs] + [(msk(t), 1, 0) for t in A] + [(msk(t), 0, 1) for t in B]
    assert all(bin(m).count('1') + nx + ny in (3, 4) for m, nx, ny in core)   # size 3 only for a reduced pair-block
    valid = np.zeros(1 << nU, bool)
    for bx in (0, 1):
        for by in (0, 1):
            ok = np.ones(1 << nU, bool)
            for m, nx, ny in core:
                h = Z & m
                extra_red = (nx and bx) or (ny and by)                 # the list contains a red colour among x, y
                extra_blue = (nx and not bx) or (ny and not by)        # ... a blue colour among x, y
                meets = (h != 0) | bool(extra_red)
                inside = (h == m) & (not extra_blue)
                ok &= meets & ~inside
            valid |= ok
    fams = [[(msk(p), 2) for p in pairs], [(msk(t), len(t)) for t in A], [(msk(t), len(t)) for t in B]]

    code = PC.copy()
    for fam in fams:
        cols = [ln * 4 + PC[Z & m] for m, ln in fam]
        st = np.stack(cols, 1)
        if mode == 'S':
            st = np.sort(st, 1)
        for q in range(st.shape[1]):
            code = code * 16 + st[:, q]
    law = {}
    for key, w in entries:
        size, fs = key[0], key[1:]
        assert w > 0 and len(fs) == 3
        cc = size
        for fam, items in zip(fams, fs):
            assert len(items) == len(fam)
            its = [ln * 4 + mt for ln, mt in items]
            assert all(0 <= mt <= ln <= 3 for ln, mt in items)
            if mode == 'S':
                its.sort()
            for v in its:
                cc = cc * 16 + v
        assert cc not in law, 'duplicate class'
        law[cc] = w
    codes = np.array(sorted(law), dtype=np.int64)
    ws = [law[cx] for cx in sorted(law)]
    vz = Z[valid]
    vc = code[valid]
    idx = np.searchsorted(codes, vc)
    idx[idx >= len(codes)] = 0
    hit = codes[idx] == vc
    allz = vz[hit]
    cls = idx[hit]
    nc = len(codes)
    sizes = np.bincount(cls, minlength=nc)
    assert (sizes > 0).all(), 'empty class'
    Lc = 1
    for s in sizes:
        Lc = math.lcm(Lc, int(s))
    coef = [w * (Lc // int(s)) for w, s in zip(ws, sizes)]      # Python ints: mass per member
    total = Lc * sum(ws)
    worst = 0
    for S in S4:
        h = allz & S
        for sel in (h == S, h == 0):
            cnt = np.bincount(cls[sel], minlength=nc)             # exact counts
            v = sum(cf * int(n) for cf, n in zip(coef, cnt) if n)
            if v > worst:
                worst = v
    return worst, total


def parse_twostar(path, kind):
    lines = [l for l in open(path).read().split('\n') if l.strip()]
    h = lines[0].split()
    if kind in ('16', '19'):
        assert h[0] == 'M'
        flat = h[1]
        k = 4 if kind == '16' else 5
        assert len(flat) == k * k
        M = [[int(flat[k * i + j]) for j in range(k)] for i in range(k)]
        assert all(sum(r) == 3 for r in M) and all(sum(col) == 3 for col in zip(*M))
        ent = []
        for l in lines[1:]:
            s, u, ap, bp, w = l.split()
            assert len(ap) == k and len(bp) == k
            ent.append(((int(s), ((2, int(u)),), tuple((3, int(ch)) for ch in ap), tuple((3, int(ch)) for ch in bp)), int(w)))
        return ('2star', flat), M, 1, 'S', ent
    typ, flat = h[0], h[1]
    mode = h[2] if len(h) > 2 else 'S'
    assert typ in ('I', 'II') and mode in ('S', 'U')
    if typ == 'I':
        k = 5
        M = [[int(flat[5 * i + j]) for j in range(5)] for i in range(5)]
        assert [sum(r) for r in M] == [3, 3, 3, 3, 2] == [sum(col) for col in zip(*M)]
        npairs = 1
    else:
        k = 4
        M = [[int(flat[4 * i + j]) for j in range(4)] for i in range(4)]
        assert all(sum(r) == 3 for r in M) and all(sum(col) == 3 for col in zip(*M))
        npairs = 2
    assert len(flat) == k * k
    ent = []
    for l in lines[1:]:
        p = l.split()
        assert len(p) == 5
        fs = tuple(tuple((int(t[0]), int(t[1])) for t in p[1 + q].split('.')) for q in range(3))
        assert all(len(t) == 2 for q in range(3) for t in p[1 + q].split('.'))
        ent.append(((int(p[0]),) + fs, int(p[4])))
    return (typ, flat), M, npairs, mode, ent


def task_twostar(paths, kind):
    res = []
    for path in paths:
        tag, M, npairs, mode, ent = parse_twostar(os.path.join(HERE, path), kind)
        worst, total = check_twostar(M, npairs, mode, ent)
        res.append((tag, tuple(tuple(r) for r in M), worst, total, os.path.basename(path)))
    return res


def task_matrix(rs, nperm):
    seen, n, tot = matrix_classes(rs, nperm)
    return seen, n, tot


def task_burnside(d, a, U, disj):
    return burnside_star_classes(d, a, U, disj)


def task_nobit_census(U):
    return {k: nobit_classes(k, U) for k in range(5)}


# ============================================================================================================
# 5.  DRIVER
# ============================================================================================================
def main():
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    t0 = time.time()
    jobs = {}
    pool = Pool(nproc)
    sub = lambda name, fn, *args: jobs.__setitem__(name, pool.apply_async(fn, args))

    # ---- big jobs first
    NP16 = 12
    for part in range(NP16):
        sub(('k16', part), task_key, 'n16/laws_d7_a3.txt', 15, 7, 3, True, True, False, None, part, NP16)
    for part in range(3):
        sub(('k17_72', part), task_key, 'n17/laws7_2.txt', 16, 7, 2, True, True, True, (7, 2, 24), part, 3)
    for part in range(4):
        sub(('k17_73', part), task_key, 'n17/laws7_3.txt', 16, 7, 3, True, True, True, (7, 3, 24), part, 4)
    f18 = sorted(os.listdir(os.path.join(HERE, 'n18/laws18')))
    for part in range(6):
        sub(('t18', part), task_twostar, ['n18/laws18/' + f for f in f18[part::6]], '18')
    f19 = sorted(os.listdir(os.path.join(HERE, 'n19/laws')))
    for part in range(3):
        sub(('t19', part), task_twostar, ['n19/laws/' + f for f in f19[part::3]], '19')
    f16 = sorted(os.listdir(os.path.join(HERE, 'n16/tslaws')))
    sub('t16', task_twostar, ['n16/tslaws/' + f for f in f16], '16')
    # ---- censuses
    for key in ((7, 3, 15, False), (7, 2, 16, False), (7, 3, 16, False), (6, 0, 16, False), (6, 1, 16, False),
                (6, 2, 16, False), (6, 3, 16, False), (6, 2, 15, False), (6, 3, 15, False), (5, 2, 14, False),
                (6, 3, 14, False), (5, 2, 13, True)):
        sub(('burn',) + key, task_burnside, *key)
    for U in (12, 13, 14, 15):
        sub(('nbc', U), task_nobit_census, U)
    sub('mat4', task_matrix, (3, 3, 3, 3), 4)
    sub('mat5a', task_matrix, (3, 3, 3, 3, 2), 4)
    sub('mat5', task_matrix, (3, 3, 3, 3, 3), 5)
    # ---- group laws
    sub('g13', task_group, 'n13/laws_q13.json', 12, None, None, False)
    sub('g14', task_group, 'n14/laws_q14.json', 13, None, None, False)
    sub('g14b', task_group, 'n14/laws_q14_d5_bit.json', 13, 5, 2, True)
    sub('g15', task_group, 'n15/laws1_q15.json', 14, None, None, False)
    sub('g15b52', task_group, 'n15/bitlaws_q15_d5_a2.json', 14, 5, 2, True)
    for part in range(3):
        sub(('g15b63', part), task_group, 'n15/bitlaws_q15_d6_a3.json', 14, 6, 3, True, part * 100, (part + 1) * 100)
    sub('g16', task_group, 'n16/laws1_q16.json', 15, None, None, False)
    sub('g16b62', task_group, 'n16/bitlaws_q16_d6_a2.json', 15, 6, 2, True)
    sub('g16b63', task_group, 'n16/bitlaws_q16_d6_a3.json', 15, 6, 3, True)
    pool.close()

    # n = 17, degree 6 and the two x-blue laws: small, done in the main process (needs per-line a)
    k17_6 = []
    with open(os.path.join(HERE, 'n17/laws6.txt')) as fh:
        for i, line in enumerate(fh):
            if not line.strip():
                continue
            hdr, types, rows = parse_key_line(line, True)
            d, a, nout = hdr
            assert d == 6 and 0 <= a <= 3 and nout == 25
            worst, total = check_key_law(16, types, 6, a, rows, True, True)
            k17_6.append((a, canon_types(types, 6, a), worst, total, i))
    k17_nb = {}
    with open(os.path.join(HERE, 'n17/laws_nobit.txt')) as fh:
        for i, line in enumerate(fh):
            if not line.strip():
                continue
            hdr, types, rows = parse_key_line(line, True)
            dm, a, nout = hdr
            assert dm == a and a in (0, 1) and nout == 24 and a not in k17_nb
            # only the a left tails are modelled; x is always blue (rows with b = 1 are rejected)
            worst, total = check_key_law(16, types, a, a, rows, False, False)
            k17_nb[a] = (worst, total)
    assert set(k17_nb) == {0, 1}

    R = {}
    for name, job in jobs.items():
        R[name] = job.get()
    pool.join()

    out = []

    def pr(*a):
        s = ' '.join(str(x) for x in a)
        print(s, flush=True)
        out.append(s)

    allok = True
    summary = []
    worst_overall = []

    def fl(fr):
        return '%.6f' % float(fr)

    def cell(pal, name, nout, p, count=None):
        """exact test nout * p < 1"""
        ok = nout * p < 1
        pr('  n=%d  %-46s N_out=%d  laws=%s  worst p=%s  N_out*p=%s  %s' % (
            pal, name, nout, count if count is not None else '-', p, fl(nout * p), 'OK' if ok else 'FAIL'))
        worst_overall.append((nout * p, pal, name))
        return ok

    # ---------------- census results
    pr('== censuses (regenerated here) ==')
    burn = {k[1:]: v for k, v in R.items() if isinstance(k, tuple) and k[0] == 'burn'}
    for k in sorted(burn):
        pr('  stars d=%d a=%d on %d points%s: %d multisets, %d classes (Burnside)' % (
            k[0], k[1], k[2], ' (left tails disjoint)' if k[3] else '', burn[k][1], burn[k][0]))
    nbc = {U: R[('nbc', U)] for U in (12, 13, 14, 15)}
    for U in nbc:
        pr('  k distinct triples in a %d-set, k=0..4: %s classes' % (U, '/'.join(str(len(nbc[U][k])) for k in range(5))))
        assert [len(nbc[U][k]) for k in range(5)] == [1, 1, 3, 12, 66]
    mat4, n4, tot4 = R['mat4']
    mat5a, n5a, tot5a = R['mat5a']
    mat5, n5, tot5 = R['mat5']
    pr('  4x4 matrices, line sums 3: %d matrices, %d classes' % (tot4, n4))
    pr('  5x5 matrices, line sums (3,3,3,3,2): %d matrices, %d classes' % (tot5a, n5a))
    pr('  5x5 matrices, line sums 3: %d matrices, %d classes' % (tot5, n5))

    def nobit_table(pal, res):
        """res: list of (k, k, canon, p). Check one law per class, all classes; return {k: max p}, and dict."""
        U = pal - 1
        by = defaultdict(dict)
        for k, _, cn, p in res:
            assert cn not in by[k], 'two laws for one class'
            by[k][cn] = p
        for k in range(5):
            assert set(by[k]) == nbc[U][k], 'no-bit census mismatch n=%d k=%d' % (pal, k)
        return {k: max(by[k].values()) for k in range(5)}, by

    def bit_table(res, d, a, U, disj=False):
        cls = {}
        for dd, aa, cn, p in res:
            assert (dd, aa) == (d, a) and cn not in cls, 'two laws for one class'
            assert len(cn) == U
            if disj:
                assert all(bin(m & ((1 << a) - 1)).count('1') <= 1 for m in cn)
            cls[cn] = p
        assert len(cls) == burn[(d, a, U, disj)][0], 'census mismatch: %d laws, %d classes' % (len(cls), burn[(d, a, U, disj)][0])
        return max(cls.values()), len(cls)

    # ---------------- n = 13
    pr('== n = 13 ==')
    P, _ = nobit_table(13, R['g13'])
    ok13 = True
    for d in range(4, 10):
        assert 3 * d >= 12 and 13 * d <= 124
        for a in range(0, d // 2 + 1):
            ok13 &= cell(13, 'd=%d a=%d (x blue, %d left tails)' % (d, a, a), 31 - d, P[a])
    assert 3 * 3 < 12 and 13 * 10 > 124
    summary.append((13, ok13, '83 laws; least degree d=4..9, a<=d/2'))

    # ---------------- n = 14
    pr('== n = 14 ==')
    P, by = nobit_table(14, R['g14'])
    disj2 = canon_types([1, 1, 1, 2, 2, 2], 2, 2)
    assert disj2 in by[2]
    p_nd = max(p for cn, p in by[2].items() if cn != disj2)
    pb, nb = bit_table(R['g14b'], 5, 2, 13, True)
    ok14 = True
    for d in range(5, 9):
        assert 3 * d >= 13 and 14 * d <= 124
        for a in range(0, d // 2 + 1):
            if (d, a) == (5, 2):
                ok14 &= cell(14, 'd=5 a=2 left tails meeting (x blue)', 26, p_nd, 2)
                ok14 &= cell(14, 'd=5 a=2 left tails disjoint (x in T allowed)', 26, pb, nb)
            else:
                ok14 &= cell(14, 'd=%d a=%d (x blue, %d left tails)' % (d, a, a), 31 - d, P[a])
    assert 3 * 4 < 13 and 14 * 9 > 124
    pr('  (for information: x-blue law for two disjoint left tails gives 26p = %s, not < 1; not used)' % fl(26 * by[2][disj2]))
    summary.append((14, ok14, '83 + 10 laws; least degree d=5..8, a<=d/2'))

    # ---------------- n = 15
    pr('== n = 15 ==')
    P, _ = nobit_table(15, R['g15'])
    p52, n52 = bit_table(R['g15b52'], 5, 2, 14)
    p63, n63 = bit_table(R[('g15b63', 0)] + R[('g15b63', 1)] + R[('g15b63', 2)], 6, 3, 14)
    ok15 = True
    for d in range(5, 9):
        assert 3 * d >= 14 and 15 * d <= 124
        for a in range(0, d // 2 + 1):
            if (d, a) == (5, 2):
                ok15 &= cell(15, 'd=5 a=2 (x in T allowed)', 26, p52, n52)
            elif (d, a) == (6, 3):
                ok15 &= cell(15, 'd=6 a=3 (x in T allowed)', 25, p63, n63)
            else:
                ok15 &= cell(15, 'd=%d a=%d (x blue, %d left tails)' % (d, a, a), 31 - d, P[a])
    assert 3 * 4 < 14 and 15 * 9 > 124
    summary.append((15, ok15, '83 + 3 + 295 laws; least degree d=5..8, a<=d/2'))

    # ---------------- n = 16
    pr('== n = 16 ==')
    P, _ = nobit_table(16, R['g16'])
    ok16 = True
    ts = R['t16']
    ids = [mat4[M] for tag, M, w, t, f in ts]
    assert len(ts) == n4 == len(set(ids)), 'two-star census mismatch (n=16)'
    wp = max(Fr(w, t) for tag, M, w, t, f in ts)
    ok16 &= all(22 * w < t for tag, M, w, t, f in ts)
    ok16 &= cell(16, 'two colours of degree 5 (two stars)', 22, wp, len(ts))
    ok16 &= cell(16, 'a colour of degree 6, a=0 (x blue)', 25, P[0])
    ok16 &= cell(16, 'a colour of degree 6, a=1 (x blue)', 25, P[1])
    p62, n62 = bit_table(R['g16b62'], 6, 2, 15)
    p63, n63 = bit_table(R['g16b63'], 6, 3, 15)
    ok16 &= cell(16, 'a colour of degree 6, a=2 (x in T allowed)', 25, p62, n62)
    ok16 &= cell(16, 'a colour of degree 6, a=3 (x in T allowed)', 25, p63, n63)
    for a in range(3):
        ok16 &= cell(16, 'a colour of degree 7, a=%d (x blue)' % a, 24, P[a])
    k16 = [r for part in range(NP16) for r in R[('k16', part)]]
    cl = set(r[0] for r in k16)
    assert len(k16) == len(cl) == burn[(7, 3, 15, False)][0], 'census mismatch n=16 d=7 a=3'
    ok16 &= all(24 * w < t for cn, w, t, i in k16)
    wr = max(k16, key=lambda r: Fr(r[1], r[2]))
    ok16 &= cell(16, 'a colour of degree 7, a=3 (x in T allowed)', 24, Fr(wr[1], wr[2]), len(k16))
    sw, st = task_key_slow('n16/laws_d7_a3.txt', 15, 7, 3, False, wr[3])
    assert (sw, st) == (wr[1], wr[2]), 'pure-Python cross-check differs'
    pr('  pure-Python cross-check of the worst d=7 a=3 law (line %d): identical (%d/%d)' % (wr[3] + 1, sw, st))
    assert 5 + 15 * 8 > 124 and 3 * 4 < 15
    summary.append((16, ok16, '12 + 83 + 62 + 73 + 6925 laws; cases: two colours of degree 5 / a colour of degree 6 / a colour of degree 7'))

    # ---------------- n = 17
    pr('== n = 17 ==')
    ok17 = True
    for a in range(4):
        rs = [r for r in k17_6 if r[0] == a]
        cl = set(r[1] for r in rs)
        assert len(rs) == len(cl) == burn[(6, a, 16, False)][0], 'census mismatch n=17 d=6 a=%d' % a
        ok17 &= all(25 * w < t for _, cn, w, t, i in rs)
        ok17 &= cell(17, 'degree 6, a=%d (x in T allowed)' % a, 25, max(Fr(w, t) for _, cn, w, t, i in rs), len(rs))
    for a in (0, 1):
        w, t = k17_nb[a]
        ok17 &= 24 * w < t
        ok17 &= cell(17, 'degree 7, a=%d (x blue)' % a, 24, Fr(w, t), 1)
    for a, np_ in ((2, 3), (3, 4)):
        rs = [r for part in range(np_) for r in R[('k17_7%d' % a, part)]]
        cl = set(r[0] for r in rs)
        assert len(rs) == len(cl) == burn[(7, a, 16, False)][0], 'census mismatch n=17 d=7 a=%d' % a
        ok17 &= all(24 * w < t for cn, w, t, i in rs)
        wr = max(rs, key=lambda r: Fr(r[1], r[2]))
        ok17 &= cell(17, 'degree 7, a=%d (x in T allowed)' % a, 24, Fr(wr[1], wr[2]), len(rs))
        sw, st = task_key_slow('n17/laws7_%d.txt' % a, 16, 7, a, True, wr[3])
        assert (sw, st) == (wr[1], wr[2]), 'pure-Python cross-check differs'
        pr('  pure-Python cross-check of the worst d=7 a=%d law (line %d): identical' % (a, wr[3] + 1))
    assert 3 * 5 < 16 and 17 * 8 > 124
    summary.append((17, ok17, '45 + 2 + 1182 + 1725 laws; a colour of degree 6 or 7, a<=3'))

    # ---------------- n = 18
    pr('== n = 18 ==')
    ok18 = True
    t18 = [r for part in range(6) for r in R[('t18', part)]]
    I = [r for r in t18 if r[0][0] == 'I']
    II = [r for r in t18 if r[0][0] == 'II']
    assert len(I) == n5a == len(set(mat5a[r[1]] for r in I)), 'census mismatch n=18 type I'
    assert len(II) == n4 == len(set(mat4[r[1]] for r in II)), 'census mismatch n=18 type II'
    ok18 &= all(20 * w < t for tag, M, w, t, f in I) and all(21 * w < t for tag, M, w, t, f in II)
    ok18 &= cell(18, 'two degree-6 colours sharing 1 list (type I)', 20, max(Fr(r[2], r[3]) for r in I), len(I))
    ok18 &= cell(18, 'two degree-6 colours sharing 2 lists (type II)', 21, max(Fr(r[2], r[3]) for r in II), len(II))
    assert 3 * 5 < 17 and 6 * 1 + 7 * 17 > 124
    summary.append((18, ok18, '129 + 12 laws; two colours of degree 6'))

    # ---------------- n = 19
    pr('== n = 19 ==')
    t19 = [r for part in range(3) for r in R[('t19', part)]]
    assert len(t19) == n5 == len(set(mat5[r[1]] for r in t19)), 'census mismatch n=19'
    ok19 = all(20 * w < t for tag, M, w, t, f in t19)
    ok19 &= cell(19, 'two degree-6 colours (two stars)', 20, max(Fr(r[2], r[3]) for r in t19), len(t19))
    assert 3 * 5 < 18 and 6 * 1 + 7 * 18 > 124
    summary.append((19, ok19, '30 laws; two colours of degree 6'))

    pr('== summary ==')
    for pal, ok, desc in summary:
        worst = max(v for v, p, nm in worst_overall if p == pal)
        pr('PALETTE n=%d: %s  worst N_out*p = %s (%s)  [%s]' % (pal, 'CERTIFIED' if ok else 'FAILED', fl(worst), worst if len(str(worst)) < 50 else 'exact value above', desc))
        allok &= ok
    pr('arithmetic check 6*31 = 186 < C(20,2) = %d; C(12,6) = %d = 33 * C(8,6) = 33 * %d' % (math.comb(20, 2), math.comb(12, 6), math.comb(8, 6)))
    assert 6 * 31 < math.comb(20, 2) and math.comb(12, 6) == 33 * math.comb(8, 6) and math.comb(8, 6) == math.comb(8, 2)
    pr('elapsed %.0f s, %d processes' % (time.time() - t0, nproc))
    pr('ALL PALETTES CERTIFIED' if allok and len(summary) == 7 else 'NOT CERTIFIED')
    return 0 if allok else 1


if __name__ == '__main__':
    sys.exit(main())
