# independent re-check of pc_c10_c15_h OKH certificates (helpers-arbitrary mode): rebuild labels from (n, A, m, P, len, tm),
# bottoms b = r+1+t-l-d, helpers l, l+d with bottom r+1-h, cover from its value list, M by set enumeration, cost.
import sys, re
tdrop = int(sys.argv[1]) if len(sys.argv) > 1 else 0
bad = tot = 0
for line in sys.stdin:
    if not line.startswith('OKH'): continue
    d = dict(re.findall(r'(\w+)=([-\d,]+)', line))
    r, n, A, m, P, tm = (int(d[k]) for k in 'r n A m P tm'.split())
    lens = [int(x) for x in d['len'].split(',')]
    cov = re.search(r'cover=([\dx ]+?) cost', line).group(1).split()
    v3 = 3 * A % n
    vals = [A, n - A, 2 * A, n - 2 * A, v3, n - v3]; stp = [1, -1, 2, -2, 3, -3]
    for rho in range(1, m + 1):
        for k in range(6):
            if (rho - stp[k] * A) % n == 0: vals.append(n + rho)
    assert len(vals) == len(lens)
    ld = [k for k in range(4) if (P >> k) & 1 and lens[k] >= 1]
    B = {}
    ok = True
    for k in range(len(vals)):
        if not (P >> k) & 1: continue
        t = (tm >> ld.index(k)) & 1 if k in ld else 1
        b = r + 1 + t - lens[k] - vals[k] if lens[k] >= 1 else r + 1 - vals[k]
        if b < (2 if vals[k] < n else 1): ok = False
        B[vals[k]] = min(b, B.get(vals[k], 10**9))
    for i, k in enumerate(ld):
        if (tm >> i) & 1:
            for h in (lens[k], lens[k] + vals[k]):
                if h == n: continue
                hb = r + 1 - h
                if h > r or (h < n and hb < 2): ok = False
                B[h] = min(hb, B.get(h, 10**9))
    T = r * (r + 4) // 3; TGT = T + n - r - tdrop
    best = {0: 0}; sb = 0
    for c in cov:
        v, k = (int(x) for x in c.split('x'))
        if k == 0: continue
        if v not in B: ok = False; break
        sb += k * B[v]
        for _ in range(k):
            nb = dict(best)
            for z, s in best.items():
                z2 = (z + v) % n
                if z2 not in nb or s + v < nb[z2]: nb[z2] = s + v
            best = nb
    if ok and len(best) == n:
        M = max(best.values()); cost = sb + M + -(-(M + r) // n)
        ok = cost <= TGT and cost == int(d['cost'])
    else: ok = False
    tot += 1; bad += not ok
print("certificates", tot, "bad", bad)
