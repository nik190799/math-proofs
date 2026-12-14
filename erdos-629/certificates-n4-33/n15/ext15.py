# Evaluate group laws (b=0 rows on a base system of k left tails) for the extension bound:
#   E(d,a) = (32-d)*p + (a-k)*m3,  m3 = max over all triples tau of U of Pr[tau cap Z empty].
# Exact (Fractions) via group profiles: Pr[tau cap Z = empty] = sum_rows w/D prod_i C(g_i - s_i, t_i)/C(g_i, t_i).
import json, sys, math
from fractions import Fraction as F
def profiles(sizes, r):
    out = []
    def rec(i, left, cur):
        if i == len(sizes):
            if left == 0: out.append(tuple(cur))
            return
        for t in range(min(left, sizes[i]) + 1): rec(i + 1, left - t, cur + [t])
    rec(0, r, []); return out
def probs(law, exact):
    sizes = law['sizes']; D = law['D']
    rows = [(r[-len(sizes):], w) for r, w in law['rows']]
    def pr(t, inside):
        tot = 0
        for s, w in rows:
            num = 1; den = 1
            for g, si, ti in zip(sizes, s, t):
                num *= math.comb(si, ti) if inside else math.comb(g - si, ti); den *= math.comb(g, ti)
            tot += F(w * num, den) if exact else w * num / den
        return tot / D
    p = max(max(pr(t, True), pr(t, False)) for t in profiles(sizes, 4))
    m3 = max(pr(t, False) for t in profiles(sizes, 3))
    c3 = max(pr(t, True) for t in profiles(sizes, 3))
    return p, m3, c3
if __name__ == '__main__':
    laws = sum((json.load(open(f)) for f in sys.argv[1:]), [])
    res = []
    for L in laws:
        p, m3, c3 = probs(L, False)
        res.append((p, m3, c3))
    for a in (7, 8, 9, 10):
        d = 2 * a
        E = [(32 - d) * p + (a - 6) * m3 for p, m3, c3 in res]
        print('(d,a)', (d, a), 'worst E', round(max(E), 4), '#E>=1', sum(e >= 1 for e in E))
    print('max p', max(r[0] for r in res), 'max m3', max(r[1] for r in res))
