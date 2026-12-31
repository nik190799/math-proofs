# Test of Lemma C1, Lemma C2, (5) and (6) of cubic.md on ten sets of integer points, in exact arithmetic (whole numbers and fractions).
import random
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd


def need(ok, text):
    if not ok:
        print("NOT CLOSED:", text)
        raise SystemExit(1)


def dist(a, b): return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def cube_le(x, c): return x <= 0 or x**3 <= c          # x <= c^(1/3)


def check(name, P, rnd):
    N, L = len(P), len(P) ** 2
    need(len(set(P)) == N, "different points")
    pairs = defaultdict(list)
    for a in P:
        for b in P:
            if a != b: pairs[dist(a, b)].append((a, b))
    lines, rot, trans = defaultdict(set), 0, 0          # rotation -> the pairs (a, g(a))
    for D, V in pairs.items():
        for a, b in V:
            for c, d in V:
                u, v = (b[0] - a[0], b[1] - a[1]), (d[0] - c[0], d[1] - c[1])
                if u == v:
                    trans += a != c
                    continue
                re, im = u[0] * v[0] + u[1] * v[1], u[0] * v[1] - u[1] * v[0]       # D g(z) = (re + i im) z + t
                g = (re, im, D, D * c[0] - re * a[0] + im * a[1], D * c[1] - im * a[0] - re * a[1])
                f = gcd(*g)
                g = tuple(x // f for x in g)
                lines[g] |= {(a, c), (b, d)}
                rot += 1
    need(rot == sum(len(s) * (len(s) - 1) for s in lines.values()), name + ": rot")
    four = set()
    for V in pairs.values():
        for x, y in combinations({frozenset(p) for p in V}, 2):
            if not x & y: four.add(x | y)
    Q = len(four)
    need(trans <= N**3 and 8 * Q <= rot + trans, name + ": Lemma C1")
    rich = Counter(len(s) for s in lines.values())
    s = I = 0; most = Fr(0)
    for j in range(max(rich), 1, -1):
        s += rich[j]; I += j * rich[j]
        most = max(most, Fr(j * j * s, N**3))
        need(cube_le(I - Fr("3.2711") * s - L, Fr(29, 2) * (s * L) ** 2), name + ": (5)")
        if j >= 4:
            for eta in (Fr(1, 10), Fr(1, 2)):
                z = j - Fr("3.2711")
                need(s <= Fr(29, 2) * L * L / ((1 - eta) * z) ** 3 + L / (eta * z), name + ": (6)")
    # Lemma C2 (a): the plane through two lines that meet in g; the line of (a,c) is ((a+c)/2 + (z/2) i(c-a), z)
    pt = lambda a, c, z: (a[0] + c[0] - z * (c[1] - a[1]), a[1] + c[1] + z * (c[0] - a[0]), z)
    most_plane = 0
    for g in rnd.sample(sorted(lines), min(12, len(lines))):
        (a, c), (b, d) = rnd.sample(sorted(lines[g]), 2)
        o, p1, p2 = pt(a, c, 0), pt(a, c, 1), pt(b, d, 0)
        q2 = pt(b, d, 1)
        x = [p1[i] - o[i] for i in range(3)]
        y = [q2[i] - p2[i] for i in range(3)]
        n = (x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0])
        on = lambda q: sum(n[i] * (q[i] - o[i]) for i in range(3)) == 0
        need(on(p2) and on(q2), name + ": lines that meet")
        most_plane = max(most_plane, sum(on(pt(a, c, 0)) and on(pt(a, c, 1)) for a in P for c in P))
    need(most_plane <= N, name + ": Lemma C2 (a)")
    # Lemma C2 (b): the quadric of a and c1, c2, c3; A|c|^2 + B x + C y + E = 0 is the circle or line through c1-a, c2-a, c3-a
    own = other = 0
    for _ in range(10):
        a = rnd.choice(P); cs = rnd.sample(P, 3)
        X = [(c[0] - a[0], c[1] - a[1]) for c in cs]
        R = [(x * x + y * y, x, y, 1) for x, y in X]
        co = []
        for i in range(4):
            m = [[r[k] for k in range(4) if k != i] for r in R]
            det = sum(m[0][k] * (m[1][(k + 1) % 3] * m[2][(k + 2) % 3] - m[1][(k + 2) % 3] * m[2][(k + 1) % 3]) for k in range(3))
            co.append((-1) ** i * det)
        need(any(co[:3]), name + ": circle")

        def inside(b, e):
            for z in (0, 1, 2):         # a polynomial of degree 2 in z
                x, y, _ = pt((b[0] - a[0], b[1] - a[1]), (e[0] - a[0], e[1] - a[1]), z)      # 2q
                if co[0] * (x * x + y * y) + co[1] * (x + z * y) + co[2] * (y - z * x) + co[3] * (1 + z * z): return False
            return True
        F = [(b, e) for b in P for e in P if inside(b, e)]
        need(all((a, c) in F for c in cs), name + ": the three lines")
        first = [x for x in F if x[0] == a]; rest = [x for x in F if x[0] != a]
        need(all(dist(a, b) == dist(c, e) for b, e in rest for _, c in first), name + ": opposite ruling")      # they meet or are parallel
        own, other = max(own, len(first)), max(other, len(rest))
    need(own <= N and other <= 2 * N, name + ": Lemma C2 (b)")
    print("%-14s N = %2d  Q = %6d  rot/N^3 = %.2f  max j^2 s_j/N^3 = %.3f  lines in a plane %2d, in rulings %2d and %2d" % (name, N, Q, rot / N**3, most, most_plane, own, other))
    return Fr(rot, N**3), most


rnd = random.Random(5)
grid = lambda a, b: [(x, y) for x in range(a) for y in range(b)]
disc = lambda r: [(x, y) for x in range(-9, 10) for y in range(-9, 10) if x * x + y * y <= r]
sets = [("grid 4x4", grid(4, 4)), ("grid 5x7", grid(5, 7)), ("grid 6x6", grid(6, 6)), ("grid 9x9", grid(9, 9)), ("disc", disc(13)), ("larger disc", disc(25)),
        ("circle", [(x, y) for x in range(-65, 66) for y in range(-65, 66) if x * x + y * y == 4225] + [(0, 0)]),
        ("cross", [(x, 0) for x in range(16)] + [(0, y) for y in range(1, 16)]),
        ("random, dense", rnd.sample(grid(12, 12), 40)), ("random", rnd.sample(grid(200, 200), 40))]
res = [check(name, P, rnd) for name, P in sets]
need(len(res) == 10 and min(len(P) for _, P in sets) == 16 and max(len(P) for _, P in sets) == 81, "the sets")
need(max(r[0] for r in res) < 3 and max(r[1] for r in res) < 1, "the values named in the text")
print("CLOSED")
