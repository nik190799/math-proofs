# Checks the lists of closed boxes of bisector_point.cpp in integer arithmetic, without using its bookkeeping.
#   python3 cover.py FOLDER     (files slab_0.txt .. slab_55.txt)
# Line "C N k X Y H": closed for y in [.8661 k/N, .8661 (k+1)/N] and the square with centre (X,Y)/2048 and half side H/2048.
# For every y the squares of side 1/1024 that meet the open half lens x >= 1/2, |c-a| < 1 must lie in closed boxes, except those that lie in
# the discs B(b,.014) and B(m,.12), the spots T for y <= .8661/224, and the disc E1 for .8661*73/224 <= y <= .8661*76/224 (Section 10).
import sys, numpy as np
from collections import defaultdict
G = 1024; C = 10**7                                   # lengths are compared as integers in units 1/(G*C)
X, Y = np.meshgrid(np.arange(512, 1024, dtype=object), np.arange(-896, 896, dtype=object), indexing='ij')
near = np.minimum(abs(Y), abs(Y + 1)); lens = (X * X + near * near < G * G).astype(bool)
def inside(px, py, r):                                     # squares contained in the open disc; px, py, r integers in units 1/C
    dx = np.maximum(abs(X * C - px * G), abs((X + 1) * C - px * G)); dy = np.maximum(abs(Y * C - py * G), abs((Y + 1) * C - py * G))
    return (dx * dx + dy * dy < (r * G) ** 2).astype(bool)
D = C // 1000
Db = inside(C, 0, 14 * D); E1 = inside(C // 2, -2887 * C // 10000, 10 * D)
T = inside(3 * C // 4, 4330127, 4 * D) | inside(3 * C // 4, -4330127, 4 * D)
def Dm(k, N):                                              # contained in B(m,.12) for all y of the interval (ends rounded outwards)
    lo, hi = 8661 * k * C // (10000 * N), -(-8661 * (k + 1) * C // (10000 * N))
    return inside(C // 2, lo, 120 * D) & inside(C // 2, hi, 120 * D)
Ep = inside(C // 2, C // 2, 4 * D) | inside(C // 2, -C // 2, 4 * D)
boxes = 0; bad = 0; used = []
for q in range(56):
    S = defaultdict(lambda: np.zeros(lens.shape, bool)); done = False
    for l in open('%s/slab_%d.txt' % (sys.argv[1], q)):
        t = l.split(); done |= l.startswith('DONE slab %d ' % q)
        if t[0] == 'O': bad += 1; print('OPEN', l)
        if t[0] not in 'CT' or len(t) != 6: continue
        N, k, x, y, h = map(int, t[1:]); assert N % 56 == 0 and k * 56 // N == q
        e = [x - h - 1024, x + h - 1024, y - h + 1792, y + h + 1792]; assert all(v % 2 == 0 for v in e); e = [v // 2 for v in e]
        assert e[2] >= 0 and e[3] <= 1792 and e[0] >= 0
        if t[0] == 'T': assert (N, k) == (224, 0) and T[e[0]:e[1], e[2]:e[3]].all(); continue   # taken as empty for y <= .8661/224
        S[N, k][e[0]:e[1], e[2]:e[3]] = True; boxes += 1
    parts = [(56, q)] if len(S) == 1 else [(1792, k) for k in range(32 * q, 32 * q + 8)] + [(224, k) for k in range(4 * q + 1, 4 * q + 4)] if q == 0 else [(224, k) for k in range(4 * q, 4 * q + 4)]
    if q == 0:                                             # first statement of (ii): without assuming anything about T
        op = lens & ~(Db | Dm(0, 224) | S[56, 0] | S[224, 0]); n = int((op & ~(T | Ep)).sum())
        print('y <= .8661/224: squares left', int(op.sum()), 'outside T and E:', n); bad += n > 0
    for N, k in parts:                                     # closed on a longer interval of y implies closed on the shorter one
        M = Db | Dm(k, N)
        for (N1, k1), A in list(S.items()):
            if N % N1 == 0 and k * N1 // N == k1: M |= A
        open_ = lens & ~M; note = ''
        if open_.any() and (k + 1) * 224 <= N: open_ &= ~T; note = 'T'
        if open_.any() and k * 224 >= 73 * N and (k + 1) * 224 <= 76 * N: open_ &= ~E1; note = 'E1'
        if note: used.append((N, k, note))
        if open_.any(): bad += 1; print('NOT COVERED: part', k, 'of', N, 'squares', int(open_.sum()))
    if not done: bad += 1; print('slab', q, 'not finished')
print('spots used in:', used); print('closed boxes', boxes, 'problems', bad); print('COVERED' if not bad else 'NOT COVERED'); sys.exit(bad > 0)
