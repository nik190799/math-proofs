# spotmax.py PATTERN N [SECONDS]: Lemma 47, first encoding (rules of spots.py, Glucose): all size vectors (each <= 5) with sum N, up to the symmetries of the pattern: prints those that are possible
import sys, time
from itertools import product
from spots import *
P = PAT[sys.argv[1]]; N = int(sys.argv[2]); LIM = float(sys.argv[3]) if len(sys.argv) > 3 else 3600; TIMEOUT = False; m = len(P); t0 = time.time()
D = [[round(hypot(a[0]-b[0], a[1]-b[1]), 6) for b in P] for a in P]
def syms(i, s):
    if i == m: yield tuple(s); return
    for x in range(m):
        if x not in s and all(D[i][j] == D[x][s[j]] for j in range(i)): yield from syms(i + 1, s + [x])
G = list(syms(0, [])); seen = set(); n = 0; sat = []
for sz in product(range(6), repeat=m):
    if sum(sz) != N: continue
    c = min(tuple(sz[g[i]] for i in range(m)) for g in G)
    if c in seen: continue
    seen.add(c); n += 1
    if solve(P, c): sat.append(c); print('possible', c, flush=True)
    if time.time() - t0 > LIM: print('TIME'); break
print(sys.argv[1], 'sum', N, 'symmetries', len(G), 'vectors', n, 'possible', len(sat), '%.0f s' % (time.time() - t0))
print('IMPOSSIBLE for all vectors' if not sat and n == len(seen) and time.time() - t0 <= LIM else 'NOT SHOWN'); sys.exit(0 if not sat and time.time() - t0 <= LIM else 1)
