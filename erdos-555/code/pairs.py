"""The pair lists are enough: any three graphs i, j, k (repeats allowed) from the 178 contain a listed pair,
and pairs-44.txt holds every pair in which one graph has 44 lines."""
from pathlib import Path
D = Path(__file__).resolve().parent.parent / "data"
size = [sum(int(x).bit_count() for x in l.split()) // 2 for l in open(D / "graphs-43.txt")]
n = len(size)
rd = lambda f: {tuple(sorted(map(int, l.split()))) for l in open(D / f)}
P, Q = rd("pairs-main.txt"), rd("pairs-44.txt")
absent = [[(i, j) not in P for j in range(n)] for i in range(n)]
missed = sum(1 for i in range(n) for j in range(i, n) if absent[i][j]
             for k in range(j, n) if absent[i][k] and absent[j][k])
want = {(i, j) for i in range(n) for j in range(i, n) if 44 in (size[i], size[j])}
print("main pairs", len(P), "triples without a listed pair", missed)
print("pairs with a 44-line graph", len(Q), "wanted", len(want), "equal", Q == want)
raise SystemExit(0 if missed == 0 and Q == want else 1)
