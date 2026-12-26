# merge_pieces.py BASE OUT FILE...: a part of a slab that was computed in pieces.  BASE: an unfinished list of the part; FILE...: output of edge_search compiled with -DBOXES, run with LIST=1
# on boxes that fill the rest.  The boxes given to the pieces must be boxes of the halving process.
# Writes the closed boxes, in the order of edge_search, up to the first one that is in no list (exit 1 if there is one).  edge_search then reads OUT with RESUME=OUT and goes on from its end.
# The rules under which the pieces were computed are not checked: use run_piece.sh.
import sys
base, out, files = sys.argv[1], sys.argv[2], sys.argv[3:]
ONE = 2**20; H = ONE // 32
def box(l):
    w = l.split(); return (tuple(map(int, w[1:])), w[0]) if len(w) == 7 and len(w[0]) == 1 and l.endswith('\n') else None
L = open(base).readlines(); h = list(map(int, L[0].split()[1:])); assert L[0][0] == 'H' and L[1][0] == 'P' and h[0] == 4
B = {}
for l in L[2:] + [l for f in files for l in open(f)]:
    b = box(l)
    if b: assert b[1] in 'CDNMX'; B[b[0]] = b[1]
K = 101 * H; st = [(h[1], h[2], j, j + H, k, min(K, k + H)) for j in range(h[3], h[4], H) for k in range(-K, K, H)]
n = 0; miss = 0
with open(out, 'w') as f:
    f.write(L[0] + L[1])
    while st:
        b = st.pop()
        if b in B: f.write('%s %d %d %d %d %d %d\n' % ((B[b],) + b)); n += 1; continue
        w = [(b[1] - b[0]) / ONE, (b[3] - b[2]) / ONE * (b[1] / ONE), (b[5] - b[4]) / ONE * (b[1] / ONE)]; i = w.index(max(w))
        if w[i] < 3e-6 or b[2 * i + 1] - b[2 * i] < 2: miss = 1; print('not in any list:', b); break
        m = (b[2 * i] + b[2 * i + 1]) // 2; c = list(b); d = list(b); c[2 * i + 1] = m; d[2 * i] = m; st += [tuple(d), tuple(c)]
print('boxes', n, 'of', len(B)); sys.exit(miss or n != len(B))
