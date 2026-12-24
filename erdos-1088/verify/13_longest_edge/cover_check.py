# Check of the output of shared_radius.cpp; uses none of its code.        python3 cover_check.py CHART FILE...
# Each file starts with "H chart top L0 L1 target"; then lines "T i0 i1 j0 j1 k0 k1" (integers, unit 2^-20):
#   C = closed by the search; D, N, U, S = outside the region (a distance > 1; c or d within 1/16 of a or b; c and d both in U; |cd| < 1/32
#   in chart 2, covered by chart 3); X = chart 2, al < |be| in the whole box; O = given up.
# Checked for each file: (1) the boxes lie in the slab [L0,L1] x (range of the other parameters), have disjoint interiors, and their volumes add up to
# its volume, so they cover it (a finite union of closed boxes that covers up to measure zero covers all); (2) there is no O; (3) every D, N, U, S, X box
# satisfies its reason, proved again with mpmath interval arithmetic (outward rounding) or in integers; (4) the target is 18 and the forbidden
# radii (top) are the right ones for the slab.  Then: whether the slabs fill the whole range of the first parameter.
# Region (r = common radius; angles in radians):
#   chart 1: r in [1/16,1], mu in [0,51/32], del in [0,51/32] (> pi/2); chart 2: r in [1/16,1], al in [0,51/32], be in [-101/64,101/64];
#   chart 3: y in [-1/32,.875], ph in [0,101/32] (> pi), del in [0,1/32].
# Last line: COVERED if all is right and the slabs fill the range; exit status 0. PART (exit status 0) if all is right for the given slabs only.
import sys
from mpmath import iv, mpf
iv.prec = 80
U = 1 << 20
REG = {1: ((0, 51 * U // 32), (0, 51 * U // 32)), 2: ((0, 51 * U // 32), (-101 * U // 64, 101 * U // 64)), 3: ((0, 202 * U // 64), (0, U // 32))}   # grids of step 1/32
def I(a, b): return iv.mpf([mpf(a) / U, mpf(b) / U])
class G:                                                                # interval value and interval gradient (forward mode)
    def __init__(s, v, g): s.v, s.g = v, g
    def __add__(s, o): o = lift(o); return G(s.v + o.v, [x + y for x, y in zip(s.g, o.g)])
    __radd__ = __add__
    def __neg__(s): return G(-s.v, [-x for x in s.g])
    def __sub__(s, o): return s + (-lift(o))
    def __rsub__(s, o): return lift(o) - s
    def __mul__(s, o): o = lift(o); return G(s.v * o.v, [s.v * y + o.v * x for x, y in zip(s.g, o.g)])
    __rmul__ = __mul__
    def __truediv__(s, o): o = lift(o); q = s.v / o.v; return G(q, [(x - q * y) / o.v for x, y in zip(s.g, o.g)])
    def __rtruediv__(s, o): return lift(o) / s
    def __pow__(s, k): assert k == 2; return s * s
def lift(x): return x if isinstance(x, G) else G(iv.mpf(x), [iv.mpf(0)] * 3)
def gcos(x): return G(iv.cos(x.v), [-iv.sin(x.v) * y for y in x.g])
def gsin(x): return G(iv.sin(x.v), [iv.cos(x.v) * y for y in x.g])
def points(ch, b, mv=None):
    if mv is not None: return points_g(ch, b, mv)
    v0, v1, v2 = I(b[0], b[1]), I(b[2], b[3]), I(b[4], b[5])
    if ch == 1:
        c = (v0 * iv.cos(v1 + v2), v0 * iv.sin(v1 + v2)); d = (v0 * iv.cos(v1 - v2), v0 * iv.sin(v1 - v2))
    elif ch == 2:
        c = (v0 * iv.cos(v1), v0 * iv.sin(v1)); d = (1 - v0 * iv.cos(v2), v0 * iv.sin(v2))
    else:
        y, ph, de = v0, v1, v2; u = de * (de - iv.cos(ph) + 2 * y * iv.sin(ph)) / (2 - 2 * de * iv.cos(ph))
        c = (u + iv.mpf(mpf(1) / 2), y); d = (c[0] + de * iv.cos(ph), c[1] + de * iv.sin(ph))
    return c, d
def points_g(ch, b, at):                                              # at = None: whole box with gradients; else the point at (centre)
    v = [G(I(b[2*i], b[2*i+1]) if at is False else iv.mpf(mpf(b[2*i] + b[2*i+1]) / (2 * U)), [iv.mpf(1 if j == i else 0) for j in range(3)]) for i in range(3)]
    cs, sn = gcos, gsin
    if ch == 1: c = (v[0] * cs(v[1] + v[2]), v[0] * sn(v[1] + v[2])); d = (v[0] * cs(v[1] - v[2]), v[0] * sn(v[1] - v[2]))
    elif ch == 2: c = (v[0] * cs(v[1]), v[0] * sn(v[1])); d = (1 - v[0] * cs(v[2]), v[0] * sn(v[2]))
    else:
        y, ph, de = v; u = de * (de - cs(ph) + 2 * y * sn(ph)) / (2 - 2 * de * cs(ph)); c = (u + iv.mpf(mpf(1) / 2), y); d = (c[0] + de * cs(ph), c[1] + de * sn(ph))
    return c, d
def mvf(ch, b, f):                                                      # mean value form of f(c, d) on the box
    cm, dm = points_g(ch, b, True); cb, db = points_g(ch, b, False); fm, fb = f(cm, dm), f(cb, db)
    r = fm.v
    for i in range(3): h = mpf(b[2*i+1] - b[2*i]) / (2 * U); r = r + fb.g[i] * iv.mpf([-h, h])
    return r
def n2(p, q): return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2
def reason(ch, t, b):
    if t == 'X': return ch == 2 and (b[4] >= b[3] or -b[5] >= b[3])
    c, d = points(ch, b); A, B, M = (0, 0), (1, 0), (mpf(1) / 2, 0)
    if t == 'D':
        F = [lambda c, d: n2(c, A), lambda c, d: n2(c, B), lambda c, d: n2(d, A), lambda c, d: n2(d, B), lambda c, d: n2(c, d)]
        return any(x.a > 1 for x in (n2(c, A), n2(c, B), n2(d, A), n2(d, B), n2(c, d))) or any(mvf(ch, b, f).a > 1 for f in F)
    def up(f): return min(f(c, d).b, mvf(ch, b, f).b)                  # an upper bound of f on the box
    if t == 'N': return any(up(f) < mpf(1) / 256 for f in (lambda c, d: n2(c, A), lambda c, d: n2(c, B), lambda c, d: n2(d, A), lambda c, d: n2(d, B)))
    if t == 'U': return up(lambda c, d: n2(c, M)) < mpf(16) / 10000 and up(lambda c, d: n2(d, M)) < mpf(16) / 10000
    if t == 'S': return ch == 2 and up(lambda c, d: n2(c, d)) < mpf(1) / 1024
    return False
def reason_split(ch, t, b, depth=0):                                  # the reason may be proved on parts of the box
    if reason(ch, t, b): return True
    if depth >= 9: return False
    i = max(range(3), key=lambda i: b[2 * i + 1] - b[2 * i]); m = (b[2 * i] + b[2 * i + 1]) // 2
    if m == b[2 * i]: return False
    lo = list(b); hi = list(b); lo[2 * i + 1] = m; hi[2 * i] = m
    return reason_split(ch, t, tuple(lo), depth + 1) and reason_split(ch, t, tuple(hi), depth + 1)
def vol(b): return (b[1] - b[0]) * (b[3] - b[2]) * (b[5] - b[4])
def overlap(a, b): return all(max(a[2 * i], b[2 * i]) < min(a[2 * i + 1], b[2 * i + 1]) for i in range(3))
ch = int(sys.argv[1]); bad = 0; slabs = []; tot = {}
for f in sys.argv[2:]:
    L = [l.split() for l in open(f)]; h = L[0]; assert h[0] == 'H' and int(h[1]) == ch and len(h) == 6, f
    L0, L1 = int(h[3]), int(h[4]); (j0, j1), (k0, k1) = REG[ch]; S = (L0, L1, j0, j1, k0, k1); top = h[2]
    assert all(l[0] in ('C', 'D', 'N', 'U', 'S', 'X', 'O') and len(l) == 7 for l in L[1:-1]), f
    bx = [(l[0], tuple(map(int, l[1:7]))) for l in L[1:-1]]; done = L[-1][0] == 'DONE'
    inside = all(S[2 * i] <= b[2 * i] < b[2 * i + 1] <= S[2 * i + 1] for _, b in bx for i in range(3))
    volume = sum(vol(b) for _, b in bx) == vol(S)
    nO = sum(t == 'O' for t, _ in bx)
    srt = sorted(b for _, b in bx); ov = 0
    for i in range(len(srt)):                                         # sweep in the first coordinate
        for j in range(i + 1, len(srt)):
            if srt[j][0] >= srt[i][1]: break
            ov += overlap(srt[i], srt[j])
    wrong = [(t, b) for t, b in bx if t in 'DNUSX' and not reason_split(ch, t, b)]
    for w in wrong[:3]: print('  reason not proved', w)
    if ch == 1: rad = (top == '0.9375' and L1 <= 15 * U // 16) or (top == '-0.9375' and L0 >= 15 * U // 16)   # forbidden: (r,15/16), or outside [15/16,r]
    else: rad = top == '0'
    ok = done and inside and volume and nO == 0 and ov == 0 and not wrong and rad and h[5] == '18'
    for t, _ in bx: tot[t] = tot.get(t, 0) + 1
    print(f, 'boxes', len(bx), 'closed', sum(t == 'C' for t, _ in bx), 'outside the region', sum(t in 'DNUSX' for t, _ in bx), 'open', nO, 'overlaps', ov,
          'reasons not proved', len(wrong), 'target', h[5], 'OK' if ok else 'PROBLEM', flush=True)
    bad += not ok; slabs.append((L0, L1))
slabs.sort(); A, E = (U // 16, U) if ch < 3 else (-U // 32, U // 8 * 7)
full = bool(slabs) and slabs[0][0] == A and slabs[-1][1] == E and all(x[1] == y[0] for x, y in zip(slabs, slabs[1:]))
print('chart', ch, 'slabs', len(slabs), 'boxes', sum(tot.values()), tot, 'problems', bad)
print('PROBLEMS' if bad else 'COVERED' if full else 'PART'); sys.exit(bad > 0)
