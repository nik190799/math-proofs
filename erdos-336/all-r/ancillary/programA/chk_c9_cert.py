# Independent re-check of engine certificates (OK lines): bottoms (with Prefix-Lemma helper rule if mode&1),
# least subset sums by direct enumeration of the count box, cost, target.
import sys, re
mode = int(sys.argv[1]); tdrop = int(sys.argv[2]) if len(sys.argv) > 2 else 0
bad = tot = 0
for line in sys.stdin:
    if not line.startswith('OK'): continue
    d = dict(re.findall(r'(\w+)=([-\d,()]+)', line))
    r, n, e, m, P = (int(d[k]) for k in 'r n e m P'.split())
    lens = [int(x) for x in d['len'].split(',')]
    x, y, f = (int(t) for t in d['sig'].strip('()').split(','))
    i, j = int(d['i']), int(d['j'])
    A = (n + e) // 4; assert 4 * A == n + e and r == n + m
    vals = [A, n - A, 2 * A, n - 2 * A, 3 * A, n - 3 * A]
    pres = [(P >> k) & 1 for k in range(6)]
    D = {n} | {vals[k] for k in range(6) if pres[k]}
    def bot(k):
        if k >= 4: return r + 1 - vals[k]
        l = lens[k]
        if l <= 0: return r + 1 - vals[k]
        t = 1
        if mode & 1: t = int(l in D and l + vals[k] in D)
        return r + 1 + t - l - vals[k]
    T = r * (r + 4) // 3; TGT = T + n - r - tdrop
    best = {}
    for p in range(i + 1):
        for q in range(j + 1):
            for u in ([0, 1] if f >= 0 else [0]):
                s = p * vals[x] + q * vals[y] + (u * vals[f] if f >= 0 else 0)
                z = s % n
                if z not in best or s < best[z]: best[z] = s
    ok = len(best) == n and (i == 0 or pres[x]) and (j == 0 or pres[y]) and (f < 0 or pres[f])
    M = max(best.values()) if ok else None
    if ok:
        cost = i * bot(x) + j * bot(y) + (bot(f) if f >= 0 else 0) + M + -(-(M + r) // n)
        ok = cost <= TGT and cost == int(d['cost']) and M == int(d['M'])
        assert all(bot(k) >= 2 for k in range(4) if pres[k])
    tot += 1; bad += not ok
print("certificates", tot, "bad", bad)
