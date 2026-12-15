# independent checker: rebuild S(b,k) from the definitions and check an r-run with top <= T-1.
import sys
def parse(line):
    prof, wit, top = line.split('|')
    b = {int(a): int(c) for a, c in (t.split(':') for t in prof.split())}
    k = {}
    for t in wit.split():
        d, c = t.split('x'); k[int(d)] = k.get(int(d), 0) + int(c)
    return b, k, int(top)
def runtop(b, k, r, T):
    S = {0}
    for d, c in k.items():
        if c == 0: continue
        assert d in b, "k not supported on D"
        for _ in range(c):
            S = {s + x for s in S for x in (b[d], b[d] + d)}
    best = None; sl = sorted(S); run = 1
    for i in range(1, len(sl)):
        run = run + 1 if sl[i] == sl[i-1] + 1 else 1
        if run >= r and sl[i] <= T - 1: best = sl[i]; break
    return best
r = int(sys.argv[1]); T = r*(r+4)//3 - int(sys.argv[3]) if len(sys.argv) > 3 else r*(r+4)//3
ok = bad = 0
for line in open(sys.argv[2]):
    b, k, top = parse(line)
    if sum(k.values()) < 1 or any(d not in range(1, r+1) or not (1 <= b[d] <= r+1-d) for d in b): bad += 1; continue
    t = runtop(b, k, r, T)
    if t is None: bad += 1
    else: ok += 1
print(sys.argv[2], "r", r, "T", T, "ok", ok, "bad", bad)
