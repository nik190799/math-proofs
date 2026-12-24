# Checks the lists of closed squares of bisector_point2.cpp in integers, without using its bookkeeping.
#   python3 cover2.py FOLDER     (files slab_0.txt .. slab_54.txt)
# Line "C N k I J S": closed for .8661 k/N <= y <= .8661 (k+1)/N and the square [I,I+S] x [J,J+S], unit 1/32768.
# [0,.8661] is cut at all end points of the intervals that occur. For each piece every square of side 1/4096 that meets the open half lens x >= 1/2,
# |c-a| < 1 must lie in a closed square, or in B(b,.014), or for all y of the piece in B(m,.12), or for y <= .8661/224 in the discs of radius .004 about
# (.75, +-.433013), or for .8661*73/224 <= y <= .8661*76/224 in the disc of radius .01 about (.5,-.2887). Squares that are not covered in this way
# are cut into four, down to the side 1/32768.
import sys, numpy as np
U = 32768; G = 4096; g = U // G; E = 10**6; TOP = 8661 * E // 10000                  # lengths in units 1/(U*E), as integers; TOP = .8661
def inside(i, j, s, px, py, r):                                                      # square contained in the open disc; centre and radius in units 1/E
    dx = max(abs(i * E - px * U), abs((i + s) * E - px * U)); dy = max(abs(j * E - py * U), abs((j + s) * E - py * U))
    return dx * dx + dy * dy < (r * U) ** 2
def meets_lens(i, j, s): y = 0 if j <= 0 <= j + s else min(abs(j), abs(j + s)); return i * i + y * y < U * U
def exempt(i, j, s, y):                                                              # y = (k, l, N): the piece [k,l]/N
    k, l, N = y; lo = TOP * k // N; hi = -(-TOP * l // N)                            # rounded outwards
    if inside(i, j, s, E, 0, 14000) or inside(i, j, s, E // 2, lo, 120000) and inside(i, j, s, E // 2, hi, 120000): return True
    if 224 * l <= N and (inside(i, j, s, 750000, 433013, 4000) or inside(i, j, s, 750000, -433013, 4000)): return True
    return 224 * k >= 73 * N and 224 * l <= 76 * N and inside(i, j, s, 500000, -288700, 10000)
def covered(i, j, s, y, small):
    if not meets_lens(i, j, s) or exempt(i, j, s, y): return True
    if any(I <= i and i + s <= I + S and J <= j and j + s <= J + S for I, J, S in small): return True
    if s == 1: return False
    h = s // 2; return all(covered(i + p, j + q, h, y, small) for p in (0, h) for q in (0, h))
ix = np.arange(G // 2, G, dtype=np.int64)[:, None]; jx = np.arange(-G * 7 // 8, G * 7 // 8, dtype=np.int64)[None, :]
near = np.where(jx >= 0, jx, -jx - 1); LENS = ix * ix + near * near < G * G; J0 = G * 7 // 8
assert (ix[0] ** 2 + J0 ** 2 >= G * G).all()                                         # the half lens lies in |y| < 7/8
boxes = pieces = problems = 0
for q in range(55):
    C = []; done = False
    for l in open('%s/slab_%d.txt' % (sys.argv[1], q)):
        t = l.split(); done |= t[:2] == ['DONE', str(q)]
        if t[0] != 'C': continue
        N, k, i, j, s = map(int, t[1:]); assert N % 55 == 0 and s > 0 and s & (s - 1) == 0 and i % s == 0 and j % s == 0
        assert k * 55 // N == q and ((k + 1) * 55 + N - 1) // N == q + 1 and U // 2 <= i and i + s <= U and abs(j) <= U * 7 // 8 and abs(j + s) <= U * 7 // 8; C.append((N, k, i, j, s))
    F = max([c[0] for c in C] + [55]); assert all(F % c[0] == 0 for c in C); boxes += len(C)
    cuts = sorted({q * F // 55, (q + 1) * F // 55} | {c[1] * F // c[0] for c in C} | {(c[1] + 1) * F // c[0] for c in C}); bad = 0
    assert cuts[0] == q * F // 55 and cuts[-1] == (q + 1) * F // 55
    for k0, k1 in zip(cuts, cuts[1:]):                                               # y in .8661 [k0,k1]/F
        y = (k0, k1, F); pieces += 1
        M = ~LENS; small = {}
        for N, k, i, j, s in C:
            m = F // N
            if not (k * m <= k0 and k1 <= (k + 1) * m): continue
            if s >= g: M[i // g - G // 2:(i + s) // g - G // 2, j // g + J0:(j + s) // g + J0] = True
            else: small.setdefault((i // g, j // g), []).append((i, j, s))
        n = 0
        for u, v in np.argwhere(~M).tolist():
            a, b = u + G // 2, v - J0; n += not covered(a * g, b * g, g, y, small.get((a, b), []))
        if n: bad += 1; print('NOT COVERED: slab', q, 'piece', y, 'squares', n)
    if not done: bad += 1; print('slab', q, 'not finished')
    problems += bad; print('slab', q, 'pieces', len(cuts) - 1, 'closed squares', len(C), 'problems', bad, flush=True)
print('pieces', pieces, 'closed squares', boxes, 'problems', problems); print('COVERED' if not problems else 'NOT COVERED'); sys.exit(problems > 0)
