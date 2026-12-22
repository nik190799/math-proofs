"""Lemma 2 on the lists: every graph with 43 or 44 lines has at least 3 five-point sets carrying 9 or more
lines, every graph with 42 lines at least 2, and two such sets in one graph share at most one point.
Also: every listed graph has no 6-cycle and the stated number of lines."""
from itertools import combinations
from pathlib import Path
D = Path(__file__).resolve().parent.parent / "data"

def has_c6(a):
    def go(s, v, used, k):
        if k == 6:
            return a[v] >> s & 1
        return any(a[v] >> w & 1 and not used >> w & 1 and go(s, w, used | 1 << w, k + 1)
                   for w in range(s + 1, 19))
    return any(go(s, s, 1 << s, 1) for s in range(19))

ok = True
for name, sizes, need, count in (("graphs-43.txt", {43, 44}, 3, 178), ("graphs-42.txt", {42}, 2, 2288)):
    least, shared, n, bad = 99, 0, 0, 0
    for line in open(D / name):
        a = list(map(int, line.split()))
        n += 1
        sym = all((a[x] >> y & 1) == (a[y] >> x & 1) for x in range(19) for y in range(19))
        if len(a) != 19 or not sym or sum(x.bit_count() for x in a) // 2 not in sizes or has_c6(a):
            bad += 1
        P = [set(s) for s in combinations(range(19), 5) if sum(a[x] >> y & 1 for x, y in combinations(s, 2)) >= 9]
        least = min(least, len(P))
        shared = max([shared] + [len(p & q) for p, q in combinations(P, 2)])
    good = n == count and not bad and least >= need and shared <= 1
    ok &= good
    print(name, n, "graphs, bad", bad, ", least number of five-sets", least, ", most shared points", shared, "OK" if good else "FAIL")
raise SystemExit(0 if ok else 1)
