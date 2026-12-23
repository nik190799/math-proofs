"""R(C6, C6, C8) = 13 and R(C6, C8, C8) = 15.  Needs python-sat; uses three_colours.py.
usage: three_colours_c6.py colourings
       three_colours_c6.py degree LIST13             no graph without a 6-cycle on 14 vertices has minimum degree 5 or more
       three_colours_c6.py split13 PART PARTS        edges outside each cover on 13 vertices: C6-free + C8-free
       three_colours_c6.py split14 PART PARTS        edges outside each cover on 14 vertices: C8-free + C8-free
       three_colours_c6.py hosts LEFT                the graphs in LEFT are the two graphs behind data/splits-14.txt
       three_colours_c6.py unique K                  all splits of the edges outside the K-th of these graphs (K = 0, 1)
"""
import sys
from itertools import combinations

from three_colours import cycles, graph6, inside, read_masks


def check(name, n, lengths):
    c = read_masks(name)
    assert len(c) == 3 and all(len(g) == n for g in c) and not any(g[v] >> v & 1 for g in c for v in range(n))
    for u, v in combinations(range(n), 2):
        assert sum(g[u] >> v & 1 for g in c) == 1 and all((g[u] >> v & 1) == (g[v] >> u & 1) for g in c)
    assert not any(cycles(g, k) for g, k in zip(c, lengths))
    print(n, "vertices, forbidden cycles", lengths, "colouring checked, class sizes",
          [sum(x.bit_count() for x in g) // 2 for g in c])


def degree(name):
    graphs = [graph6(l.strip()) for l in open(name) if l.strip()]
    size = [sum(x.bit_count() for x in g) // 2 for g in graphs]
    top = [g for g, e in zip(graphs, size) if e == max(size)]
    print("13 vertices: most edges", max(size), "attained by", len(top), "graphs, largest degrees",
          [max(x.bit_count() for x in g) for g in top])
    assert max(size) == 30 and all(max(x.bit_count() for x in g) > 5 for g in top)


def system(h, a, b):
    """clauses: the true edges outside h contain no a-cycle, the false ones no b-cycle"""
    from pysat.solvers import Cadical153
    n = len(h)
    assert all((h[u] >> v & 1) == (h[v] >> u & 1) for u in range(n) for v in range(n))
    rest = [((1 << n) - 1) & ~(1 << v) & ~h[v] for v in range(n)]
    deg = [r.bit_count() for r in rest]
    edges = sorted((e for e in combinations(range(n), 2) if rest[e[0]] >> e[1] & 1),
                   key=lambda e: -deg[e[0]] - deg[e[1]])
    num = {}
    for k, (u, v) in enumerate(edges):
        num[u, v] = num[v, u] = k + 1
    s = Cadical153()
    for length, sign in ((a, -1), (b, 1)):
        for c in cycles(rest, length):
            s.add_clause([sign * num[c[j - 1], c[j]] for j in range(length)])
    if a == b:
        s.add_clause([1])  # the two classes can be exchanged
    return s, edges, num


def split(name, n, a, part, parts):
    for i, h in enumerate(read_masks(name)):
        if i % parts == part:
            assert len(h) == n
            s, edges, _ = system(h, a, 8)
            print("cover", n, i, "edges left", len(edges), "SPLITS" if s.solve() else "no split", flush=True)


def read_splits():
    """(host graph, {edge: class}) for each line of data/splits-14.txt"""
    out = []
    for row in read_masks("splits-14.txt"):
        n, col = row[0], dict(zip(combinations(range(row[0]), 2), row[1:]))
        h = [0] * n
        for (u, v), c in col.items():
            if c == 0:
                h[u] |= 1 << v
                h[v] |= 1 << u
        out.append((h, {e: c for e, c in col.items() if c}))
    return out


def host_list():
    hosts = []
    for h, _ in read_splits():
        if h not in hosts:
            hosts.append(h)
    return hosts


def hosts(name):
    left = [graph6(l.strip()) for l in open(name) if l.strip()]
    hs = host_list()
    size = lambda g: sum(x.bit_count() for x in g)
    assert len(left) == len(hs) == 2
    for g in left:
        assert sum(size(g) == size(h) and inside(g, h) for h in hs) == 1
    assert not inside(left[0], left[1])
    print("the graphs not covered on 14 vertices are the two graphs of splits-14.txt")


def unique(k):
    h = host_list()[k]
    s, edges, num = system(h, 8, 8)
    known = [c for g, c in read_splits() if g == h]
    for c in known:
        sign = 1 if c[edges[0]] == 1 else -1  # exchange the classes if needed
        lits = [num[e] * sign * (1 if c[e] == 1 else -1) for e in edges]
        assert s.solve(assumptions=lits)
        s.add_clause([-x for x in lits])
    print("graph", k, "known splits", len(known), "ANOTHER SPLIT" if s.solve() else "no other split", flush=True)


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "colourings":
        check("colouring-12-668.txt", 12, (6, 6, 8))
        check("colouring-14-688.txt", 14, (6, 8, 8))
    elif a[0] == "degree":
        degree(a[1])
    elif a[0] == "split13":
        split("covers-13-hexagon.txt", 13, 6, int(a[1]), int(a[2]))
    elif a[0] == "split14":
        split("covers-14-hexagon.txt", 14, 8, int(a[1]), int(a[2]))
    elif a[0] == "hosts":
        hosts(a[1])
    else:
        unique(int(a[1]))
