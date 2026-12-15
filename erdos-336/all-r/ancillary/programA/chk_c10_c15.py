# independent re-check of pc_c10_c15 OK certificates: rebuild labels (E1 values + lifts) from (n, A, m), bottoms from the
# printed lengths via the Prefix Lemma (helper rule if mode&1), least subset sums by set enumeration, cost, target.
import sys, re
mode = int(sys.argv[1]); tdrop = int(sys.argv[2]) if len(sys.argv) > 2 else 0
bad = tot = cons = 0
for line in sys.stdin:
    if not line.startswith('OK'): continue
    d = dict(re.findall(r'(\w+)=([-\d,]+)', line))
    r, n, A, m, P = (int(d[k]) for k in 'r n A m P'.split())
    lens = [int(x) for x in d['len'].split(',')]
    cnt = [int(x) for x in d['cnt'].split(',')]
    assert r == n + m
    v3 = 3 * A % n
    vals = [A, n - A, 2 * A, n - 2 * A, v3, n - v3]; stp = [1, -1, 2, -2, 3, -3]
    for rho in range(1, m + 1):
        for k in range(6):
            if (rho - stp[k] * A) % n == 0: vals.append(n + rho)
    assert len(vals) == len(cnt), (line, vals)
    pres = [(P >> k) & 1 for k in range(len(vals))]
    D = {n} | {vals[k] for k in range(len(vals)) if pres[k]}
    def bot(k):
        if lens[k] <= 0: return r + 1 - vals[k]
        l = lens[k]; t = 1
        if mode & 1: t = int(l in D and l + vals[k] in D)
        return r + 1 + t - l - vals[k]
    T = r * (r + 4) // 3; TGT = T + n - r - tdrop
    best = {0: 0}
    for k, c in enumerate(cnt):
        for _ in range(c):
            nb = dict(best)
            for z, s in best.items():
                z2 = (z + vals[k]) % n
                if z2 not in nb or s + vals[k] < nb[z2]: nb[z2] = s + vals[k]
            best = nb
    ok = len(best) == n and all(pres[k] for k in range(len(cnt)) if cnt[k])
    if ok:
        M = max(best.values())
        cost = sum(cnt[k] * bot(k) for k in range(len(cnt))) + M + -(-(M + r) // n)
        ok = cost <= TGT and M == int(d['M']) and cost == int(d['cost']) and all(bot(k) >= (2 if vals[k] < n else 1) for k in range(len(cnt)) if pres[k])
    tot += 1; bad += not ok
print("certificates", tot, "bad", bad)
