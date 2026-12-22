"""R(C4, C8, C8) = 13.  Needs nauty's geng and python-sat.
usage: three_colours.py colouring
       three_colours.py maximal < graph6                 edge-maximal graphs among the C4-free graphs read
       three_colours.py cover LISTFILE                   every graph of the list lies inside a graph of data/covers-13.txt
       three_colours.py split PART PARTS                 the edges outside each cover do not split into two C8-free classes
"""
import os
import sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


def read_masks(name):
    return [list(map(int, l.split())) for l in open(os.path.join(DATA, name)) if l.strip()]


def graph6(s):
    n = ord(s[0]) - 63
    bits = "".join(format(ord(c) - 63, "06b") for c in s[1:])
    g, k = [0] * n, 0
    for j in range(n):
        for i in range(j):
            if bits[k] == "1":
                g[i] |= 1 << j
                g[j] |= 1 << i
            k += 1
    return g


def cycles(g, length):
    """every cycle of the given length, as a list of vertices, once each"""
    n = len(g)
    out = []

    def grow(path, used):
        if len(path) == length:
            if g[path[-1]] >> path[0] & 1 and path[1] < path[-1]:
                out.append(path[:])
            return
        for y in range(path[0] + 1, n):
            if g[path[-1]] >> y & 1 and not used >> y & 1:
                path.append(y)
                grow(path, used | 1 << y)
                path.pop()

    for s in range(n):
        grow([s], 1 << s)
    return out


def colouring():
    c = read_masks("colouring-12.txt")
    assert len(c) == 3 and all(len(g) == 12 for g in c)
    for u, v in combinations(range(12), 2):
        assert sum(g[u] >> v & 1 for g in c) == 1 and all((g[u] >> v & 1) == (g[v] >> u & 1) for g in c)
    assert not any(g[v] >> v & 1 for g in c for v in range(12))
    assert not cycles(c[0], 4) and not cycles(c[1], 8) and not cycles(c[2], 8)
    print("12 vertices: colouring checked, class sizes", [sum(x.bit_count() for x in g) // 2 for g in c])


def maximal():
    total = 0
    for line in sys.stdin:
        s = line.strip()
        if not s:
            continue
        g = graph6(s)
        n = len(g)
        total += 1
        ok = True
        for x in range(n):
            reach = 0  # ends of paths with 3 edges from x
            for y in range(n):
                if g[x] >> y & 1:
                    for z in range(n):
                        if g[y] >> z & 1 and z != x:
                            reach |= g[z] & ~(1 << y)
            if ((1 << n) - 1) & ~g[x] & ~reach & ~(1 << x):
                ok = False
                break
        if ok:
            print(s)
    print(total, file=sys.stderr)


def inside(g, h):
    n = len(g)
    order = []
    while len(order) < n:
        order.append(max((v for v in range(n) if v not in order),
                         key=lambda v: (sum(g[v] >> w & 1 for w in order), g[v].bit_count())))
    f = {}

    def go(k, used):
        if k == n:
            return True
        v = order[k]
        c = (1 << n) - 1 & ~used
        for w in order[:k]:
            if g[v] >> w & 1:
                c &= h[f[w]]
        while c:
            x = (c & -c).bit_length() - 1
            c &= c - 1
            if h[x].bit_count() >= g[v].bit_count():
                f[v] = x
                if go(k + 1, used | 1 << x):
                    return True
        return False

    return go(0, 0)


def cover(name):
    graphs = [graph6(l.strip()) for l in open(name) if l.strip()]
    hs = read_masks("covers-13.txt")
    missed = sum(not any(inside(g, h) for h in hs) for g in graphs)
    print("edge-maximal graphs", len(graphs), "covers", len(hs), "not covered", missed)
    assert len(graphs) == 3012 and missed == 0


def split(part, parts):
    from pysat.solvers import Cadical153
    for i, h in enumerate(read_masks("covers-13.txt")):
        if i % parts != part:
            continue
        n = len(h)
        assert n == 13 and all((h[u] >> v & 1) == (h[v] >> u & 1) for u in range(n) for v in range(n))
        rest = [((1 << n) - 1) & ~(1 << v) & ~h[v] for v in range(n)]
        deg = [r.bit_count() for r in rest]
        edges = sorted((e for e in combinations(range(n), 2) if rest[e[0]] >> e[1] & 1),
                       key=lambda e: -deg[e[0]] - deg[e[1]])
        num = {}
        for k, (u, v) in enumerate(edges):
            num[u, v] = num[v, u] = k + 1
        s = Cadical153()
        s.add_clause([1])  # the two classes can be exchanged
        cyc = cycles(rest, 8)
        for c in cyc:
            q = [num[c[j - 1], c[j]] for j in range(8)]
            s.add_clause(q)
            s.add_clause([-x for x in q])
        print("cover", i, "edges left", len(edges), "8-cycles", len(cyc), "SPLITS" if s.solve() else "no split", flush=True)


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "colouring":
        colouring()
    elif a[0] == "maximal":
        maximal()
    elif a[0] == "cover":
        cover(a[1])
    else:
        split(int(a[1]), int(a[2]))
