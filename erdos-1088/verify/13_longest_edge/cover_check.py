# cover_check.py: check of the lists written by edge_search.cpp for Claim C15 (target 13); uses none of its code.   python3 cover_check.py CHART FILE...
# Each file: header "H chart top L0 L1 target 0 -1", a line "P <settings>", lines "T i0 i1 j0 j1 k0 k1" (unit 2^-20), and at the end DONE.
# T = C: closed by the search;  D: a distance > 1;  N: c or d within 1/16 of a or b;  U: c and d both in the disc of radius .04 about (1/2,0)
# (charts 1, 2 only);  X: chart 2, al < |be|;  M: |cd| < .08 (charts 1, 2 only);  O: given up.
# Checked: (1) the boxes lie in the slab times the range of the other parameters, have disjoint interiors and the right total volume; (2) no O or other
# letter; (3) each D, N, U, X, M box satisfies its reason (interval arithmetic, mpmath); (4) target 13, and the settings line is the one below;
# (5) the slabs fill [1/16,1].
# Region: chart 4: r in [1/16,1], al in [0,51/32], psi in [-101/32,101/32];  c = r e^{i al}, d = c + r e^{i psi}.
#   chart 1: r in [1/16,1], mu, del in [0,51/32];  chart 2: r in [1/16,1], al in [0,51/32], be in [-101/64,101/64].
# (The header field "top" belongs to forbidden radii of an earlier claim, which NOBAN=1 switches off; it is 0.9375 for chart 1 and 0 otherwise.)
# Last line: COVERED (exit 0), PART (exit 0: all right, slabs do not fill the range), PROBLEMS (exit 1).
import sys
WN = 0; TARGET = "13"
from mpmath import iv, mpf
iv.prec = 80
U = 1 << 20
REG = {1: ((0, 51 * U // 32), (0, 51 * U // 32)), 2: ((0, 51 * U // 32), (-101 * U // 64, 101 * U // 64)), 4: ((0, 51 * U // 32), (-101 * U // 32, 101 * U // 32))}
# The admissible settings line: the rules of Lemma 45(d), Lemma 46(a) to (c), Lemma 47 and (R1) or (R2).
PA = 'P SMALL=1 CLUS=3 DCAP=5 ETA=0.0555 SM25=25.0001 NOBAN=1 '
T4 = 'PAIRF=0 MINCD=0 WNUM=0 SPOT=1 ORDER=6-96u'; T1 = 'PAIRF=7 MINCD=0.08 WNUM=0 SPOT=1 ORDER=-'
SET = {4: PA + T4, 1: PA + T1, 2: PA + T1}
UOK = {1: True, 2: True, 4: False}   # c, d both in U: chart 4 has |cd| = |ca| >= .46 there, so the letter never occurs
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
        assert ch == 4
        c = (v0 * iv.cos(v1), v0 * iv.sin(v1)); d = (c[0] + v0 * iv.cos(v2), c[1] + v0 * iv.sin(v2))
    return c, d
def points_g(ch, b, at):                                              # at = None: whole box with gradients; else the point at (centre)
    v = [G(I(b[2*i], b[2*i+1]) if at is False else iv.mpf(mpf(b[2*i] + b[2*i+1]) / (2 * U)), [iv.mpf(1 if j == i else 0) for j in range(3)]) for i in range(3)]
    cs, sn = gcos, gsin
    if ch == 1: c = (v[0] * cs(v[1] + v[2]), v[0] * sn(v[1] + v[2])); d = (v[0] * cs(v[1] - v[2]), v[0] * sn(v[1] - v[2]))
    elif ch == 2: c = (v[0] * cs(v[1]), v[0] * sn(v[1])); d = (1 - v[0] * cs(v[2]), v[0] * sn(v[2]))
    else: c = (v[0] * cs(v[1]), v[0] * sn(v[1])); d = (c[0] + v[0] * cs(v[2]), c[1] + v[0] * sn(v[2]))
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
    if t == 'U': return UOK[ch] and up(lambda c, d: n2(c, M)) < mpf(16) / 10000 and up(lambda c, d: n2(d, M)) < mpf(16) / 10000
    if t == 'M': return ch < 3 and up(lambda c, d: n2(c, d)) < mpf(64) / 10000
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
CR = -1; ch = int(sys.argv[1]); assert ch in REG; bad = 0; slabs = []; tot = {}
for f in sys.argv[2:]:
    T = open(f).read().split('\n'); L = [l.split() for l in T if l]; h = L[0]; setting = len(T) > 1 and T[1] == SET[ch]; L.pop(1); assert h[0] == 'H' and int(h[1]) == ch and len(h) == 8, f
    L0, L1 = int(h[3]), int(h[4]); (j0, j1), (k0, k1) = REG[ch]; S = (L0, L1, j0, j1, k0, k1); top = h[2]
    assert all(l[0] in ('C', 'D', 'N', 'U', 'X', 'M', 'O') and len(l) == 7 for l in L[1:-1]), f
    bx = [(l[0], tuple(map(int, l[1:7]))) for l in L[1:-1]]; done = L[-1][0] == 'DONE'
    inside = all(S[2 * i] <= b[2 * i] < b[2 * i + 1] <= S[2 * i + 1] for _, b in bx for i in range(3))
    volume = sum(vol(b) for _, b in bx) == vol(S)
    nO = sum(t == 'O' for t, _ in bx)
    srt = sorted(b for _, b in bx); ov = 0
    for i in range(len(srt)):                                         # sweep in the first coordinate
        for j in range(i + 1, len(srt)):
            if srt[j][0] >= srt[i][1]: break
            ov += overlap(srt[i], srt[j])
    wrong = [(t, b) for t, b in bx if t in 'DNUXM' and not reason_split(ch, t, b)]
    for w in wrong[:3]: print('  reason not proved', w)
    ok = done and L[-1][1:3] == h[3:5] and inside and volume and nO == 0 and ov == 0 and not wrong and setting and h[2] == ('0.9375' if ch == 1 else '0') and h[5:] == [TARGET, '0', '-1']
    for t, _ in bx: tot[t] = tot.get(t, 0) + 1
    print(f, 'boxes', len(bx), 'closed', sum(t == 'C' for t, _ in bx), 'outside the region', sum(t in 'DNUXM' for t, _ in bx), 'open', nO, 'overlaps', ov,
          'reasons not proved', len(wrong), 'settings', 'right' if setting else 'WRONG', 'target', h[5], 'OK' if ok else 'PROBLEM', flush=True)
    bad += not ok; slabs.append((L0, L1))
slabs.sort()
full = bool(slabs) and slabs[0][0] == U // 16 and slabs[-1][1] == U and all(x[1] == y[0] for x, y in zip(slabs, slabs[1:]))
print('chart', ch, 'slabs', len(slabs), 'boxes', sum(tot.values()), tot, 'problems', bad)
print('PROBLEMS' if bad else 'COVERED' if full else 'PART'); sys.exit(bad > 0)
