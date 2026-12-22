"""pairs-43-43.txt meets every triple of 43-line graphs (repeats allowed); pairs-44-44.txt holds all pairs of 44-line graphs."""
from pathlib import Path
D = Path(__file__).resolve().parent.parent / "data"
size = [sum(int(x).bit_count() for x in l.split()) // 2 for l in open(D / "graphs-43.txt")]
rd = lambda f: {tuple(sorted(map(int, l.split()))) for l in open(D / f)}
P, Q = rd("pairs-43-43.txt"), rd("pairs-44-44.txt")
s = [i for i, e in enumerate(size) if e == 43]
t = [i for i, e in enumerate(size) if e == 44]
absent = {i: [j for j in s if j >= i and (i, j) not in P] for i in s}
sets = {i: set(absent[i]) for i in s}
missed = sum(1 for i in s for j in absent[i] for k in absent[j] if k in sets[i])
want = {(i, j) for i in t for j in t if i <= j}
print("pairs of 43-line graphs", len(P), "triples without a listed pair", missed)
print("pairs of 44-line graphs", len(Q), "wanted", len(want), "equal", Q == want)
raise SystemExit(0 if missed == 0 and Q == want else 1)
