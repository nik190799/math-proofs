#!/usr/bin/env python3
# cover.py K_DIR: every point (x,h) with x >= 0, h > 0 and every s in (0,.01] lies in a chart of k/mid.sh or k/far.sh, or in a named place
# (the closed discs of radius .1 about 0 and 1, Section 6). The charts are read from the calls of the two scripts: they run here with
# stand-ins for the programs that only record their arguments. Last line "COVER: ... uncovered 0" and exit code 0, or exit code 1.
#  middle part [0,4]^2: cells in (x,h), closed; a cell is covered by
#    A     (ch 0): it lies in the range of the chart and at distance >= d from every stratum of its file (line x=r or point);
#    strip (ch 1 and ch 2 at x=v): |x-v| <= e, h in the common range, distance >= d from the points of its file. ch 1 takes |x-v| <= Q s,
#          ch 2 takes s <= q|x-v|, |x-v| <= e; with Q q >= 1 every s in (0,.01] is taken;
#    corner (ch 5 and ch 6 at a point): max(|x-a|,|h-b|) <= w. ch 5 takes max <= M s, ch 6 takes s <= q max, max <= w, on each side; M q >= 1.
#    A point at distance exactly d from a stratum of A (of a strip) lies in the strip (the corner) of that stratum; this is checked too.
#  far part max(x,h) >= 4 (so 1/|y| <= 1/4), by the direction theta in [0,pi/2]:
#    chart 0: theta in [p0,p1], 1/|y| <= q1.  chart 3: h in [p0,p1], 1/|y| <= q1.  chart 4: theta in [p0,p1], 1/|y| <= theta q1.
#    chart 1: x in [p0,p1], 1/h <= q1.  chart 2: 1/x in [p0,p1], x/h <= q1.
#    theta <= p1 of chart 4 is covered by charts 3, 4 if 1/p1(3) <= q1(4) (sin theta <= theta); theta >= t is covered by charts 1, 2 and the
#    middle part if cot t <= q1(2), x in [0,4] for chart 1 with 1/h <= 1/4, 1/x <= 1/4 for chart 2.
import sys, os, subprocess, tempfile, math, shutil
K = os.path.abspath(sys.argv[1]); T = tempfile.mkdtemp(); B = os.path.join(T, 'bin'); W = os.path.join(T, 'w'); os.makedirs(B); os.makedirs(W)
rec = os.path.join(T, 'rec.txt')
fake = {'sweep': 'echo "SWEEP REDO=${REDO:-} OWN=${OWN:-} ARGS $*" >> %s; : > "${16}"; echo "KE stand-in: boxes 1 left 0 time 0 closed"' % rec,
        'far': 'echo "FAR FL2=${FL2:-} HORI=${HORI:-} ARGS $*" >> %s; echo "KF stand-in closed boxes 1 left 0 time 0"' % rec}
for n, c in fake.items():
    open(os.path.join(B, n), 'w').write('#!/bin/bash\n' + c + '\n'); os.chmod(os.path.join(B, n), 0o755)
for f in os.listdir(K):
    if f.endswith('.txt'): shutil.copy(os.path.join(K, f), W)
for s in ('mid.sh', 'far.sh'): subprocess.run(['bash', os.path.join(K, s), B, '33'], cwd=W, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
S = []; Fa = []
for l in open(rec):
    w = l.split(); a = w[w.index('ARGS') + 1:]
    if w[0] == 'SWEEP' and w[1] == 'REDO=' and w[2] == 'OWN=': S.append(a)
    if w[0] == 'FAR' and a[0] == 'sweep': Fa.append((w[1] == 'FL2=1', w[2] == 'HORI=1', a))
bad = []; S1 = .01; E = 1e-12   # E: rounding of the decimal values of the charts in double
def strata(f):
    o = []
    p = os.path.join(W, f)
    if os.path.exists(p):
        for l in open(p):
            t = l.split()
            if t: o.append((int(t[0]), float(t[1]), float(t[2]), float(t[3])))
    return o
A = []; strips = {}; corners = {}
for a in S:
    ch, kind, v0, v, sgn = int(a[0]), int(a[1]), float(a[2]), float(a[3]), int(a[4]); p0, p1, q0, q1, e1 = map(float, a[5:10]); R, r0 = float(a[13]), float(a[14])
    st = strata(a[16]) if len(a) > 16 else []
    if r0 > .1: bad.append('disc radius %g > .1' % r0)
    if ch == 0: A.append((p0, p1, q0, q1, e1, st))
    elif ch in (1, 2) and kind == 0: strips.setdefault(v, []).append((ch, sgn, p0, p1, q0, q1, e1, st))
    elif ch in (5, 6): corners.setdefault((v0, v), []).append((ch, sgn, p0, p1, q0, q1, e1))
# strip families
SF = {}
for v, L in strips.items():
    c1 = [t for t in L if t[0] == 1]; c2 = {t[1]: t for t in L if t[0] == 2}
    need = [1] if v == 0 else [1, -1]
    if not c1 or any(g not in c2 for g in need): bad.append('strip %g incomplete' % v); continue
    Qm = max(min(t[5], -t[4] if v > 0 else 1e9) for t in c1 if t[6] >= S1)
    if v == 0 and min(t[4] for t in c1) > 0: Qm = 0
    e = min(c2[g][6] for g in need); q = min(c2[g][5] for g in need)
    if Qm * q < 1 or min(c2[g][4] for g in need) > 0: bad.append('strip %g: Q q < 1' % v); continue
    H0 = max([t[2] for t in c1] + [c2[g][2] for g in need]); H1 = min([t[3] for t in c1] + [c2[g][3] for g in need])
    st = [x for t in c1 + [c2[g] for g in need] for x in t[7]]
    SF[v] = (e, H0, H1, [x for x in st if x[0] == 2])
CF = {}
for (a, b), L in corners.items():
    c5 = [t for t in L if t[0] == 5]; c6 = {t[1]: t for t in L if t[0] == 6}
    if not c5: bad.append('corner %g %g: no chart 5' % (a, b)); continue
    t5 = c5[0]; M = min(t5[3], t5[5], -t5[4], -t5[2] if a != 0 else 1e9)
    if a == 0 and t5[2] > 0: M = 0
    sides = [1, 3, 4] + ([2] if a != 0 else []); ok = t5[6] >= S1 and all(g in c6 for g in sides)
    if ok:
        for g in sides:
            t = c6[g]; lo = -1 if (g in (1, 2) or a != 0) else 0
            if t[2] > lo or t[3] < 1 or t[4] > 0 or t[5] * M < 1: ok = False
    if not ok: bad.append('corner %g %g incomplete' % (a, b)); continue
    CF[(a, b)] = min(c6[g][6] for g in sides)
def dmin(x0, x1, y0, y1, a, b): return math.hypot(max(0, x0 - a, a - x1), max(0, y0 - b, b - y1))
def dmax(x0, x1, y0, y1, a, b): return math.hypot(max(abs(x0 - a), abs(x1 - a)), max(abs(y0 - b), abs(y1 - b)))
def inA(x0, x1, y0, y1):
    for p0, p1, q0, q1, e1, st in A:
        if e1 < S1 or not (p0 <= x0 + E and x1 <= p1 + E and q0 <= y0 + E and y1 <= q1 + E): continue
        ok = True
        for k, a, r, d in st:
            if k == 0 and (0 if x0 <= r <= x1 else min(abs(x0 - r), abs(x1 - r))) < d * (1 - 1e-9): ok = False   # sweep leaves out a box only inside d(1-1e-9)
            if k == 2 and dmin(x0, x1, y0, y1, a, r) < d * (1 - 1e-9): ok = False
        if ok: return True
    return False
def inS(x0, x1, y0, y1):
    for v, (e, H0, H1, st) in SF.items():
        if max(abs(x0 - v), abs(x1 - v)) <= e + E and H0 <= y0 + E and y1 <= H1 + E and all(dmin(x0, x1, y0, y1, a, r) >= d * (1 - 1e-9) for k, a, r, d in st): return True
    return False
def inC(x0, x1, y0, y1): return any(max(abs(x0 - a), abs(x1 - a), abs(y0 - b), abs(y1 - b)) <= w + E for (a, b), w in CF.items())
def inD(x0, x1, y0, y1): return any(dmax(x0, x1, y0, y1, m, 0) <= .1 for m in (0, 1))
# boundaries of A and of the strips lie in the next family
for p0, p1, q0, q1, e1, st in A:
    for k, a, r, d in st:
        if k == 0:
            ok = r in SF and SF[r][0] >= d and SF[r][2] >= q1
            if ok and SF[r][1] > q0: ok = all(inD(x, x, q0, SF[r][1]) for x in (r - d, r + d) if x >= 0)   # below the strip: in a disc
            if not ok: bad.append('boundary of the stratum x=%g of A not in a strip' % r)
        if k == 2 and not any(abs(a - c[0]) < 1e-12 and abs(r - c[1]) < 1e-12 and w >= d for c, w in CF.items()): bad.append('boundary of the point (%g,%g) of A not in a corner' % (a, r))
for v, (e, H0, H1, st) in SF.items():
    for k, a, r, d in st:
        if not any(abs(a - c[0]) < 1e-12 and abs(r - c[1]) < 1e-12 and w >= d for c, w in CF.items()): bad.append('boundary of the point (%g,%g) of the strip %g not in a corner' % (a, r, v))
# middle part: cells; the grid contains all boundary values
xs = {0., 4.}; ys = {0., 4.}
for v, (e, H0, H1, st) in SF.items(): xs |= {v - e, v + e}; ys |= {H0, H1}
for (a, b), w in CF.items(): xs |= {a - w, a + w}; ys |= {b - w, b + w}
for p0, p1, q0, q1, e1, st in A:
    for k, a, r, d in st: xs |= ({r - d, r + d} if k == 0 else {a - d, a + d}); ys |= ({r - d, r + d} if k == 2 else set())
def grid(v):
    o = []
    for x in sorted(x for x in v if 0 <= x <= 4):
        if not o or x > o[-1] + 1e-12: o.append(x)
    o[-1] = 4.; return o
xs = grid(xs); ys = grid(ys)
nc = 0; unc = []
def cell(x0, x1, y0, y1, dep):
    global nc
    nc += 1
    if len(unc) >= 20: return
    if inD(x0, x1, y0, y1) or inA(x0, x1, y0, y1) or inS(x0, x1, y0, y1) or inC(x0, x1, y0, y1): return
    if dep > 60 or max(x1 - x0, y1 - y0) < 1e-6:
        unc.append((x0, x1, y0, y1)); return
    if x1 - x0 >= y1 - y0: m = (x0 + x1) / 2; cell(x0, m, y0, y1, dep + 1); cell(m, x1, y0, y1, dep + 1)
    else: m = (y0 + y1) / 2; cell(x0, x1, y0, m, dep + 1); cell(x0, x1, m, y1, dep + 1)
sys.setrecursionlimit(10000)
for i in range(len(xs) - 1):
    for j in range(len(ys) - 1):
        if len(unc) < 20: cell(xs[i], xs[i + 1], ys[j], ys[j + 1], 0)
# far part
F = {}
for fl2, hori, a in Fa:
    fch = int(a[2]); s0, s1, p0, p1, q1 = map(float, a[3:8])
    if s0 > 0 or s1 < S1: continue
    F.setdefault(fch, []).append((p0, p1, q1))
fu = []
def has(k): return k in F and F[k]
if not all(has(k) for k in (0, 1, 2, 3, 4)): fu.append('far: a chart is missing')
else:
    c0 = F[0]; c3 = max(F[3], key=lambda t: t[1]); c4 = max(F[4], key=lambda t: t[1]); c1 = F[1][0]; c2 = F[2][0]
    hor = c4[0] <= 0 and c3[0] <= 0 and 1 / c3[1] <= c4[2] and c3[2] >= .25
    t_v = math.atan(1 / c2[2]) if c2[2] > 0 else 9
    ver = c1[0] <= 0 and c1[1] >= 4 and c1[2] >= .25 and 1 / c1[2] <= 4 and c2[0] <= 0 and c2[1] >= .25
    if not hor: fu.append('far: charts 3, 4 do not fit')
    if not ver: fu.append('far: charts 1, 2 do not fit')
    th = c4[1]                                          # covered: [0, th]; then charts 0 in order
    for p0, p1, q1 in sorted(c0):
        if q1 >= .25 and p0 <= th: th = max(th, p1)
    if th < t_v: fu.append('far: directions %.6g to %.6g not covered' % (th, t_v))
for u in unc[:5]: print('uncovered cell x %.6g %.6g h %.6g %.6g' % u)
for m in bad + fu: print(m)
print('COVER: middle charts %d (A %d, strips %d, corners %d), far charts %d, cells %d, uncovered %d, other faults %d' % (len(S), len(A), len(SF), len(CF), sum(len(v) for v in F.values()), nc, len(unc), len(bad) + len(fu)))
shutil.rmtree(T)
sys.exit(1 if unc or bad or fu else 0)
