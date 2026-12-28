# cover_check.py: check of the lists written by edge_search.cpp (Claim C15, target 11); uses none of its code.
#   python3 cover_check.py CHART FILE...      last line COVERED (exit 0), PART (exit 0: every file right, but they do not fill the region), PROBLEMS (exit 1)
# File: "H chart L0 L1 J0 J1 11", "P <settings>", lines "T i0 i1 j0 j1 k0 k1" (unit 2^-20), "DONE boxes n open 0 seconds s".
# Checked: header, settings line (see LINE), box count of the last line; only the letters C D N M X; every D, N, M, X box satisfies its reason (interval arithmetic,
# mpmath, value and mean value form, subdivision); the boxes tile the job's block exactly (integers, recursion on cuts, and the volume);
# the blocks tile [r0,1] with r0 <= 1/46, x (range of the second parameter), each with the whole range of the third one.
# D: a distance > 1;  N: c or d within 1/46 of a or b;  M: |cd| < .0217 (charts 1, 2 only);  X: chart 2, al <= |be|.   No letter U.
# chart 4: c = r e^{i al}, d = c + r e^{i psi}, al in [0,51/32], psi in [-101/32,101/32];  chart 1: c, d = r e^{i(mu +- del)}, mu, del in [0,51/32];
# chart 2: c = r e^{i al}, d = 1 - r e^{-i be}, al in [0,51/32], be in [-101/64,101/64].
import sys
from mpmath import iv, mpf
iv.prec = 80; sys.setrecursionlimit(10000)
U = 1 << 20; H = U // 32
REG = {1: (0, 51 * H, 0, 51 * H), 2: (0, 51 * H, -101 * H // 2, 101 * H // 2), 4: (0, 51 * H, -101 * H, 101 * H)}
# The settings line: the caps for the unions of discs are those of Lemma 60.
CAPS = '10,10,12,13,13,13,10,10,12,11,11,12,12,12,12'
CASE = {4: 'PAIRF=0 MINCD=0 ORDER=2-96u', 1: 'PAIRF=7 MINCD=0.0217 ORDER=-', 2: 'PAIRF=7 MINCD=0.0217 ORDER=-'}
def settings(ch, r=False): return 'P SMALL=1 CLUS=1 DCAP=6 ETA=0.0555 SM25=529.001 L39=0 SPOT=0 UNION=0.0235:.015:.01,%s RHO=0.02173913 UR=0.0111 TIER=1 VC=1%s RULE=0 %s' % (CAPS, ' R15=1:0' if r else '', CASE[ch])
# A list written by edge_search_r.cpp has the further entry R15=1:0 (Lemma 63, nothing added to the cap).  It is accepted only for the blocks named here (chart, L0, L1, J0, J1):
VARIANT = {(4, 600746, 611669, 524288, 557056)}                         # chart 4, slab 55, part 16 of 51
def rules(ch, line, block): return 'standard' if line == settings(ch) else 'variant' if ch == 4 and line == settings(ch, True) and (ch,) + tuple(block) in VARIANT else None
RHO2 = (1, 2116); MIN2 = (217 ** 2, 10 ** 8)                             # exact fractions: squares of 1/46 and of .0217
def I(a, b): return iv.mpf([mpf(a) / U, mpf(b) / U])
class G:                                                                # interval with interval gradient
    def __init__(s, v, g): s.v, s.g = v, g
    def __add__(s, o): return G(s.v + o.v, [x + y for x, y in zip(s.g, o.g)]) if isinstance(o, G) else G(s.v + o, s.g)
    __radd__ = __add__
    def __neg__(s): return G(-s.v, [-x for x in s.g])
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o): return G(s.v * o.v, [s.v * y + o.v * x for x, y in zip(s.g, o.g)])
def gcos(x): return G(iv.cos(x.v), [-iv.sin(x.v) * y for y in x.g])
def gsin(x): return G(iv.sin(x.v), [iv.cos(x.v) * y for y in x.g])
def pos(ch, v, cs, sn):
    r, s, t = v
    if ch == 1: return (r * cs(s + t), r * sn(s + t)), (r * cs(s - t), r * sn(s - t))
    c = (r * cs(s), r * sn(s))
    if ch == 2: return c, (1 - r * cs(t), r * sn(t))
    return c, (c[0] + r * cs(t), c[1] + r * sn(t))
def sq(x):
    if isinstance(x, G): return G(x.v ** 2, [2 * x.v * y for y in x.g])
    return x ** 2
def dist2(c, d): return {'ca': sq(c[0]) + sq(c[1]), 'cb': sq(c[0] - 1) + sq(c[1]), 'da': sq(d[0]) + sq(d[1]), 'db': sq(d[0] - 1) + sq(d[1]), 'cd': sq(c[0] - d[0]) + sq(c[1] - d[1])}
def bounds(ch, b):                                                      # [lower, upper] bounds of the five squares: value form, then mean value form
    v = [I(b[2 * i], b[2 * i + 1]) for i in range(3)]; D = dist2(*pos(ch, v, iv.cos, iv.sin)); yield {k: (x.a, x.b) for k, x in D.items()}
    E = [[iv.mpf(int(i == j)) for j in range(3)] for i in range(3)]
    m = [iv.mpf(mpf(b[2 * i] + b[2 * i + 1]) / (2 * U)) for i in range(3)]
    F0 = dist2(*pos(ch, m, iv.cos, iv.sin)); F = dist2(*pos(ch, [G(v[i], E[i]) for i in range(3)], gcos, gsin)); R = {}
    for k in D:
        x = F0[k]
        for i in range(3): h = mpf(b[2 * i + 1] - b[2 * i]) / (2 * U); x = x + F[k].g[i] * iv.mpf([-h, h])
        R[k] = (max(x.a, D[k].a), min(x.b, D[k].b))
    yield R
def below(x, q): return (iv.mpf(x) * q[1]).b < q[0]
def reason(ch, t, b, depth=0):
    if t == 'X': return ch == 2 and (b[4] >= b[3] or -b[5] >= b[3])
    if t == 'M' and ch == 4: return False
    for B in bounds(ch, b):
        if t == 'D' and any(x[0] > 1 for x in B.values()): return True
        if t == 'N' and any(below(B[k][1], RHO2) for k in ('ca', 'cb', 'da', 'db')): return True
        if t == 'M' and below(B['cd'][1], MIN2): return True
    if depth >= 24: return False
    i = max(range(3), key=lambda i: b[2 * i + 1] - b[2 * i]); m = (b[2 * i] + b[2 * i + 1]) // 2
    if m == b[2 * i]: return False
    lo = list(b); hi = list(b); lo[2 * i + 1] = m; hi[2 * i] = m
    return reason(ch, t, lo, depth + 1) and reason(ch, t, hi, depth + 1)
def vol(b): return (b[1] - b[0]) * (b[3] - b[2]) * (b[5] - b[4])
def tiles(reg, bx):                                                     # do the boxes (all meet the interior of reg) cover reg, with disjoint interiors in reg?
    st = [(reg, bx)]
    while st:
        reg, bx = st.pop()
        if not bx: return 'hole at %s' % (reg,)
        if any(all(b[2 * i] <= reg[2 * i] and b[2 * i + 1] >= reg[2 * i + 1] for i in range(3)) for b in bx):
            if len(bx) > 1: return 'overlap in %s' % (reg,)
            continue
        best = None                                                     # cut at the median face inside reg, in the direction with the most faces
        for i in range(3):
            f = sorted(x for b in bx for x in b[2 * i:2 * i + 2] if reg[2 * i] < x < reg[2 * i + 1])
            if f and (best is None or len(f) > best[0]): best = (len(f), i, f[len(f) // 2])
        _, i, m = best                                                  # exists: no box covers reg, and each of them meets its interior
        lo = list(reg); hi = list(reg); lo[2 * i + 1] = m; hi[2 * i] = m
        st.append((tuple(lo), [b for b in bx if b[2 * i] < m])); st.append((tuple(hi), [b for b in bx if b[2 * i + 1] > m]))
    return ''
def check(ch, f):
    T = open(f).read().split('\n'); J0, J1, K0, K1 = REG[ch]
    if len(T) < 4 or T[-1] != '': return None, 'file not complete', {}
    h = T[0].split()
    if len(h) != 7 or h[0] != 'H' or h[1] != str(ch) or h[6] != '11': return None, 'header', {}
    if rules(ch, T[1], map(int, h[2:6])) is None: return None, 'settings', {}
    e = T[-2].split()
    if len(e) != 7 or e[0] != 'DONE' or e[1] != 'boxes' or e[3:5] != ['open', '0']: return None, 'not DONE', {}
    L0, L1, j0, j1 = map(int, h[2:6]); reg = (L0, L1, j0, j1, K0, K1); bx = []; n = {}
    if not (0 < L0 < L1 <= U and J0 <= j0 < j1 <= J1): return None, 'block outside the region', {}
    for l in T[2:-2]:
        w = l.split()
        if len(w) != 7 or w[0] not in ('C', 'D', 'N', 'M', 'X'): return None, 'line ' + l, {}
        b = tuple(map(int, w[1:]))
        if not all(reg[2 * i] <= b[2 * i] < b[2 * i + 1] <= reg[2 * i + 1] for i in range(3)): return None, 'box outside: ' + l, {}
        bx.append((w[0], b)); n[w[0]] = n.get(w[0], 0) + 1
    if len(bx) != int(e[2]) + n.get('X', 0): return None, 'box count', n
    if sum(vol(b) for _, b in bx) != vol(reg): return None, 'volume', n
    t = tiles(reg, [b for _, b in bx])
    if t: return None, t, n
    for t, b in bx:
        if t != 'C' and not reason(ch, t, b): return None, 'reason not proved: %s %s' % (t, b), n
    return reg[:4], rules(ch, T[1], reg[:4]), n
if __name__ == '__main__':
    ch = int(sys.argv[1]); assert ch in REG; bad = 0; bl = []; tot = {}; ln = {'standard': 0, 'variant': 0}
    for f in sys.argv[2:]:
        try: r, msg, n = check(ch, f)
        except (ValueError, IndexError, OSError) as x: r, msg, n = None, 'unreadable: %s' % x, {}
        for t in n: tot[t] = tot.get(t, 0) + n[t]
        print(f, n, 'OK, settings line: ' + msg if r else 'PROBLEM: ' + msg, flush=True)
        if r: bl.append(r); ln[msg] += 1
        else: bad += 1
    J0, J1 = REG[ch][:2]; lo = min((b[0] for b in bl), default=U); full = bool(bl) and 46 * lo <= U and max(b[1] for b in bl) == U
    m = tiles((lo, U, J0, J1, 0, 1), [b + (0, 1) for b in sorted(set(bl))]) if full else 'range of r not filled'  # the same block twice (a job run again) is harmless
    print('chart', ch, 'settings lines:', ', '.join('%s: %d' % x for x in ln.items()))
    print('chart', ch, 'files', len(sys.argv) - 2, 'boxes', sum(tot.values()), tot, 'problems', bad, m)
    print('PROBLEMS' if bad else 'PART' if m else 'COVERED'); sys.exit(bad > 0)
