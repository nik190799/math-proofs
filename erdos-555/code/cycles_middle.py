#!/usr/bin/env python3
"""Tests for proof-cycles-middle.md and proof-cycles-middle-2.md.

Each combinatorial step is tested on small graphs, and for most steps a false
version is tested too, which must be caught.  Standard library only, fixed
seeds, exact arithmetic (integers and fractions).  The proof does not depend
on this program.  Exit status 1 if a test fails.
"""
import itertools
import random
import sys
from collections import Counter, deque
from fractions import Fraction as Fr

SEEDS = (1, 2, 3)
failed = False


def report(name, count, bad, caught=None):
    """bad: violations of the true statement; caught: dict of false versions."""
    global failed
    ok = count > 0 and bad == 0 and all(v > 0 for v in (caught or {}).values())
    failed |= not ok
    extra = ''.join('; false version (%s) caught %d times' % kv for kv in (caught or {}).items())
    print('%-4s %s: %d cases, %d violations%s' % ('ok' if ok else 'FAIL', name, count, bad, extra), flush=True)


# ---------------------------------------------------------------- graphs
def ed(u, v):
    return (u, v) if u < v else (v, u)


def graph(pairs, pts=()):
    """adjacency sets; the points are renamed 0,1,2,..."""
    ix = {}
    for v in itertools.chain(pts, *pairs):
        ix.setdefault(v, len(ix))
    A = {i: set() for i in ix.values()}
    for u, v in pairs:
        if u != v:
            A[ix[u]].add(ix[v])
            A[ix[v]].add(ix[u])
    return A


def edges(A):
    return [(u, v) for u in A for v in A[u] if u < v]


def component(A, s):
    seen = {s}
    todo = [s]
    for u in todo:
        for w in A[u]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen


def induced(A, S):
    return {v: A[v] & S for v in A if v in S}


def connected_part(A):
    best = max((component(A, v) for v in A), key=len)
    return graph(edges(induced(A, best)), sorted(best))


def dist(A, s):
    d = {s: 0}
    todo = deque([s])
    while todo:
        u = todo.popleft()
        for w in A[u]:
            if w not in d:
                d[w] = d[u] + 1
                todo.append(w)
    return d


def cycles(A, most):
    """all cycles with at most `most` points, each one once"""
    out = []
    for s in A:
        st = [(s,)]
        while st:
            p = st.pop()
            for w in A[p[-1]]:
                if w == s and len(p) > 2 and p[1] < p[-1]:
                    out.append(p)
                elif w > s and w not in p and len(p) < most:
                    st.append(p + (w,))
    return out


def cedges(c):
    return [ed(c[i - 1], c[i]) for i in range(len(c))]


def has_cycle(A, L):
    def go(p, seen):
        if len(p) == L:
            return p[0] in A[p[-1]]
        for w in A[p[-1]]:
            if w > p[0] and w not in seen:
                seen.add(w)
                p.append(w)
                if go(p, seen):
                    return True
                p.pop()
                seen.discard(w)
        return False
    return any(go([v], {v}) for v in A)


def girth(A):
    best = 10 ** 9
    for s in A:
        d = {s: 0}
        par = {s: None}
        todo = deque([s])
        while todo:
            u = todo.popleft()
            for w in A[u]:
                if w not in d:
                    d[w] = d[u] + 1
                    par[w] = u
                    todo.append(w)
                elif par[u] != w:
                    best = min(best, d[u] + d[w] + 1)
    return best


def small_graphs(most):
    """all connected labelled graphs on 3..most points"""
    for n in range(3, most + 1):
        P = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(P)):
            if bin(mask).count('1') >= n - 1:
                A = graph([e for i, e in enumerate(P) if mask >> i & 1], range(n))
                if len(component(A, 0)) == n:
                    yield A


def planted(rng):
    """rings of odd length, hubs, glued cliques, theta graphs, chords"""
    k = rng.randrange(7)
    E = []
    if k == 0:
        a, l = rng.choice((2, 3, 4)), rng.choice((3, 5))
        for i in range(l):
            E += itertools.combinations([('j', i), ('j', (i + 1) % l)] + [('x', i, t) for t in range(a - 2)], 2)
    elif k == 1:
        for i in range(rng.choice((2, 3))):
            c = ['h'] + [('w', i, t) for t in range(rng.choice((2, 4)))]
            E += [(c[q - 1], c[q]) for q in range(len(c))]
    elif k == 2:
        for i in range(rng.choice((3, 4))):
            c = ['a'] + [('t', i, t) for t in range(rng.randrange(1, 4))] + ['b']
            E += zip(c, c[1:])
    elif k == 3:
        s = rng.choice((1, 2))
        for i in range(rng.choice((2, 3))):
            E += itertools.combinations([('s', t) for t in range(s)] + [('g', i, t) for t in range(rng.choice((2, 3)))], 2)
    elif k == 4:
        m = rng.choice((8, 9, 10, 11))
        E += [(i, (i + 1) % m) for i in range(m)] + [(i, m - i) for i in range(1, m // 2) if rng.random() < .5 and m - i != i]
    elif k == 5:
        m, q = rng.randrange(7, 10), rng.uniform(.25, .45)
        E += [e for e in itertools.combinations(range(m), 2) if rng.random() < q]
    else:
        m = rng.choice((7, 8, 9))
        E += [(i, (i + 1) % m) for i in range(m)] + [('h', i) for i in range(m) if rng.random() < .5]
    pts = sorted({v for e in E for v in e}, key=str)
    for _ in range(rng.randrange(3)):
        E.append(tuple(rng.sample(pts, 2)))
    return connected_part(graph(E))


def long_ring(rng):
    """a cycle of length 12..18 with chords, hubs and two-step links"""
    m, k = rng.randrange(12, 19), rng.randrange(4)
    E = [(i, (i + 1) % m) for i in range(m)]
    for _ in range(rng.randrange(2, 6)):
        if k == 0:
            u, v = rng.sample(range(m), 2)
        elif k == 1:
            u = rng.randrange(1, m // 2)
            v = m - u + rng.choice((0, 0, 1))
        elif k == 2:
            u, v = 0, rng.randrange(2, m - 1)
        else:
            u = rng.randrange(m)
            v = u + rng.choice((2, 3, 4, 5))
        u, v = u % m, v % m
        if u != v:
            if rng.random() < .5:
                E.append((u, v))
            else:
                h = ('w', rng.randrange(3))
                E += [(u, h), (h, v)]
    return graph(E)


# ---------------------------------------------------------------- Lemma A
def test_lemma_a():
    def endpairs(A):
        P = {}
        for s in A:
            st = [(s,)]
            while st:
                p = st.pop()
                for w in A[p[-1]]:
                    if w not in p:
                        P.setdefault(len(p), set()).add(ed(s, w))
                        st.append(p + (w,))
        return P
    n = bad = c1 = c2 = 0
    for m in range(4, 10):
        ring = [(i, (i + 1) % m) for i in range(m)]
        for a in [None] + list(range(2, m // 2 + 1)):
            P = endpairs(graph(ring + ([(0, a)] if a else []), range(m)))
            for c in range(1, 2 ** (m - 1)):
                f = [c >> i & 1 for i in range(m)]
                alt = all(f[i - 1] != f[i] for i in range(m))
                for l in range(1, m):
                    found = any(f[u] != f[v] for u, v in P[l])
                    exc = alt and l % 2 == 0
                    if a is None:
                        c1 += not found and not exc
                    else:
                        n += 1
                        exc = exc and a % 2 == 1
                        bad += found == exc
                        c2 += not found
    report('Lemma A, all cycles with a chord on 4 to 9 points', n, bad,
           {'without a chord': c1, 'without the exception': c2})


# ---------------------------------------------------------------- Theorem 4
def layered(rng):
    k = rng.randrange(4)
    if k == 0:
        m, q = rng.randrange(15, 40), rng.uniform(.1, .5)
        return connected_part(graph([e for e in itertools.combinations(range(m), 2) if rng.random() < q], range(m)))
    if k == 1:
        m = rng.randrange(6, 20)
        return graph([((a, i), (a, (i + 1) % m)) for a in (0, 1) for i in range(m)] + [((0, i), (1, i)) for i in range(m)])
    if k == 2:
        E, last = [], 0
        for i in range(rng.randrange(2, 6)):
            c = [last] + [(i, t) for t in range(rng.randrange(4, 8))]
            E += itertools.combinations(c, 2)
            last = c[1]
        return graph(E)
    E, pre = [], ['o']
    for i in range(rng.randrange(4, 9)):
        new = [(i, t) for t in range(rng.randrange(2, 9))]
        for x in new:
            E += [(x, y) for y in rng.sample(pre, min(len(pre), rng.randrange(1, 5)))]
        E += [tuple(rng.sample(new, 2)) for _ in range(rng.randrange(8))]
        pre = new
    return graph(E)


def heavy(H, S, th):
    return {v for v in H if len(H[v] & S) >= th}


def test_theorem4():
    n = bad = nopeel = hang = forget = 0
    for seed in SEEDS:
        rng = random.Random(seed)
        for _ in range(350):
            G = layered(rng)
            x = rng.choice(sorted(G))
            lev = dist(G, x)
            W, th, J0 = rng.choice((2, 3, 4, 50)), rng.choice((1, 2, 3, 4)), rng.choice((1, 2, 3, 6))
            F = induced(G, set(G) - {x})
            eF = len(edges(F))
            low = [min(lev[u], lev[v]) % W if lev[u] != lev[v] else -1 for u, v in edges(F)]
            r = min(range(W), key=low.count)
            bad += low.count(r) * W > eF
            for (u, v), q in zip(edges(F), low):
                if q == r:
                    F[u].discard(v)
                    F[v].discard(u)
            win = {}
            for v in F:
                win.setdefault((lev[v] - r - 1) // W, set()).add(v)
            bad += any((lev[u] - r - 1) // W != (lev[v] - r - 1) // W for u, v in edges(F))
            for wi, pts in win.items():
                H, c = induced(F, pts), r + wi * W
                for k in range(1, W + 1):
                    bad += any(lev[v] < c + k for v in H)
                    S = {v for v in H if lev[v] == c + k}
                    if not S:
                        continue
                    n += 1
                    n0, e0 = len(H), len(edges(H))
                    S0 = set(S)
                    Q2 = heavy(H, heavy(H, S0, th), th)
                    nopeel += not S0 <= Q2
                    while True:
                        hv = heavy(H, S, th)
                        v = next((v for v in sorted(S) if len(H[v] & hv) < th), None)
                        if v is None:
                            break
                        S.discard(v)
                        H = induced(H, set(H) - {v})
                    bad += e0 - len(edges(H)) > 2 * th * n0
                    if not S:
                        continue
                    Q = [None, S]
                    for _i in range(2 * J0 + 1):
                        Q.append(heavy(H, Q[-1], th))
                    bad += not all(Q[i] <= Q[i + 2] for i in range(1, 2 * J0 + 1))
                    EH = edges(H)

                    def meet(B):
                        return sum(u in B or v in B for u, v in EH)
                    t = min(range(1, 2 * J0, 2), key=lambda t: meet(Q[t + 2] - Q[t]))
                    X, Y, B = Q[t], Q[t + 1], Q[t + 2] - Q[t]
                    bad += meet(B) * J0 > 2 * len(EH)
                    P, X0, Y0 = X & Y, X - Y, Y - X - Q[t + 2]
                    other = with_b = 0
                    for u, v in EH:
                        if not ({u, v} & (X | Y)) or {u, v} <= P or (u in X0 and v in Y0) or (v in X0 and u in Y0):
                            continue
                        with_b += 1
                        other += u not in B and v not in B
                    bad += other > 2 * th * len(H)
                    forget += with_b > 2 * th * len(H)
                    # colours and the tree of placed points
                    col = {v: rng.choice([0] * 3 + list(range(1, t + 2))) for v in H}
                    reach, par = {1: set(S)}, {}
                    for i in range(2, t + 2):
                        reach[i] = set()
                        for v in Q[i]:
                            w = next((w for w in sorted(H[v]) if w in reach[i - 1] and col[w] == i - 1), None)
                            if w is not None:
                                reach[i].add(v)
                                par[v, i] = w
                    for i, part in ((t, X), (t + 1, Y)):
                        for v in part & reach[i]:
                            if col[v] == 0:
                                p = [v]
                                for j in range(i, 1, -1):
                                    p.append(par[p[-1], j])
                                hang += 1
                                bad += len(set(p)) != i or lev[p[-1]] != c + k
                    H = induced(H, set(H) - X - Y)
                bad += bool(H)
    report('Theorem 4, windows, peeling, stopping, classification', n, bad,
           {'no peeling': nopeel, 'edges at the set B not excepted': forget})
    report('Theorem 4, hanging of uncoloured points', hang, 0)
    # depth n is too deep for Lemma C
    c = bad = 0
    for m in (3, 4):
        for h in (m - 1, m):
            E = list(itertools.combinations(range(2 * m - 1), 2))
            for v in range(2 * m - 1):
                path = ['r'] + [(v, d) for d in range(h - 1)] + [v]
                E += zip(path, path[1:])
            found = has_cycle(graph(E), 2 * m)
            bad += h < m and not found
            c += h == m and not found
    report('Lemma C, complete graph on 2n-1 points at depth n-1', 2, bad, {'depth n': c})


def test_colour_claim():
    """exact probability that v in Q_i is not i-reachable"""
    n = bad = caught = 0
    for seed in SEEDS:
        rng = random.Random(seed)
        for _ in range(45):
            m, q = rng.choice((6, 7)), rng.uniform(.5, 1)
            H = graph([e for e in itertools.combinations(range(m), 2) if rng.random() < q], range(m))
            th = rng.choice((2, 3, 4))
            Q = [None, {v for v in H if rng.random() < .5}]
            Q += [heavy(H, Q[1], th)]
            Q += [heavy(H, Q[2], th)]
            for y in (Fr(1, 4), Fr(1, 10)):
                for i in (2, 3):
                    for v in sorted(Q[i])[:1]:
                        V = [w for w in H if w != v]
                        tot = Fr(0)
                        for c in itertools.product(range(i), repeat=len(V)):
                            col = dict(zip(V, c))
                            R = set(Q[1])
                            for j in range(2, i + 1):
                                R = {u for u in Q[j] if any(w in R and w != v and col[w] == j - 1 for w in H[u])}
                            if v not in R:
                                k = c.count(0)
                                tot += y ** (len(V) - k) * (1 - (i - 1) * y) ** k
                        n += 1
                        bad += tot > (i - 1) * (1 - y) ** (th - 3)
                        caught += tot > (1 - y) ** th
    report('Theorem 4, probability of reachability (J = 3, exact)', n, bad, {'(1-y)^theta': caught})


# ---------------------------------------------------------------- Lemma 5
def classes(A, most, cyc):
    up = {e: e for e in edges(A)}

    def f(e):
        while up[e] != e:
            up[e] = up[up[e]]
            e = up[e]
        return e
    for c in cyc:
        if len(c) % 2 == 0 and len(c) <= most:
            es = cedges(c)
            for g in es[1:]:
                up[f(es[0])] = f(g)
    return {e: f(e) for e in up}


def orient(E):
    """orientation with the least maximal out-degree, by reversing paths"""
    out = {}
    for u, v in E:
        out.setdefault(u, set()).add(v)
        out.setdefault(v, set())
    while True:
        D = max(map(len, out.values()))
        for s in [v for v in out if len(out[v]) == D]:
            par, todo = {s: None}, [s]
            t = None
            for x in todo:
                if len(out[x]) <= D - 2:
                    t = x
                    break
                for z in out[x]:
                    if z not in par:
                        par[z] = x
                        todo.append(z)
            if t is not None:
                while par[t] is not None:
                    p = par[t]
                    out[p].discard(t)
                    out[t].add(p)
                    t = p
                break
        else:
            return out, D


def test_lemma5():
    res = Counter()
    gs = list(small_graphs(5))
    for seed in SEEDS:
        rng = random.Random(seed)
        gs += [planted(rng) for _ in range(130)]
    rng = random.Random(0)
    for A in gs:
        cyc = cycles(A, 8)
        m = len(A)
        D = {t: dist(A, t) for t in A}
        for r in (2, 3, 4):
            for mode, most in (('true', 2 * r), ('false', 2 * r - 2)):
                cl = classes(A, most, cyc)
                for t in A:
                    d = D[t]
                    par = {u: rng.choice([w for w in sorted(A[u]) if d[w] == d[u] - 1]) for u in A if u != t}
                    for v in A:
                        kind2 = [u for u in A[v] if u != t and d[u] < r and par.get(v) != u and par[u] != v
                                 and cl[ed(u, v)] != cl[ed(u, par[u])]]
                        res[mode, 'n'] += 1
                        res[mode, 'bad'] += len(kind2) > 1 or any(d[u] != d[v] for u in kind2)
            cl = classes(A, 2 * r, cyc)
            parts = {}
            for e, c in cl.items():
                parts.setdefault(c, []).append(e)
            dd = max(orient(E)[1] for E in parts.values())
            for q in (Fr(1, 2), Fr(1, 3), Fr(1, 5)):
                beta = m * q ** r
                if beta < 1:
                    res['ineq'] += 1
                    res['ineq bad'] += (1 - beta) * len(cl) > m * (dd + 2 / q ** 2)
    report('Lemma 5, edges of kind (ii)', res['true', 'n'], res['true', 'bad'],
           {'parts from even cycles up to 2r-2': res['false', 'bad']})
    report('Lemma 5, the inequality', res['ineq'], res['ineq bad'])


# ---------------------------------------------------------------- Lemma 6
def test_family3():
    n = bad = caught = 0
    for seed in SEEDS:
        rng = random.Random(seed)
        for _ in range(70):
            p, dep = rng.choice((1, 2, 3)), rng.randrange(1, 5)
            levels, par, c = [[0]], {}, 1
            for i in range(1, dep + 1):
                new = list(range(c, c + (rng.choice((2, 3, 6, 8)) if i < dep else 2 * p + rng.choice((2, 5, 9)))))
                c += len(new)
                for x in new:
                    par[x] = rng.choice(levels[-1])
                levels.append(new)
            # a path with 2p edges that starts in the last level; its other points are new
            xs = rng.sample(levels[-1], p + 1)
            path = [xs[0]]
            for j, x in enumerate(xs[1:]):
                path += [c + j, x]
            E = list(zip(path, path[1:]))
            anc = {}
            for x in xs:
                a = [x]
                while a[-1] != 0:
                    a.append(par[a[-1]])
                anc[x] = a
            z = next(v for v in anc[xs[0]] if all(v in a for a in anc.values()))
            for a in anc.values():
                a = a[:a.index(z) + 1]
                E += zip(a, a[1:])
            M = graph(sorted(set(ed(u, v) for u, v in E)))
            n += 1
            bad += max(max(dist(M, v).values()) for v in M) > 2 * dep + 2
            lens = {e: set() for e in edges(M)}
            for cy in cycles(M, 2 * p + 2 * dep):
                for e in cedges(cy):
                    lens[e].add(len(cy))
            for s in lens.values():
                bad += not any(p + 2 <= l <= 2 * p + 2 * dep and l % 2 == 0 for l in s)
                caught += not any(l >= 2 * p + 2 for l in s)
    report('Section 8.1, path with its tree: diameter, even cycles', n, bad, {'lengths from 2p+2 on': caught})


def test_deletion():
    n = bad = caught = 0
    for seed in SEEDS:
        rng = random.Random(seed)
        for _ in range(60):
            m, q = rng.randrange(6, 9), rng.uniform(.4, .9)
            A = graph([e for e in itertools.combinations(range(m), 2) if rng.random() < q], range(m))
            L, b = rng.choice((3, 4, 5)), rng.choice((1, 2))
            cyc = [set(cedges(c)) | {('pts', frozenset(c))} for c in cycles(A, L) if len(c) == L]
            left, gone = set(edges(A)), []
            go = True
            while go:
                go = False
                live = [c for c in cyc if all(e in left or e[0] == 'pts' for e in c)]
                for e in sorted(left):
                    thr = [next(x[1] for x in c if x[0] == 'pts') - set(e) for c in live if e in c]
                    Z = next((set(z) for r in range(b + 1) for z in itertools.combinations(sorted(set(A) - set(e)), r)
                              if all(set(z) & c for c in thr)), None)
                    if Z is not None:
                        gone.append((e, Z))
                        left.discard(e)
                        go = True
                        break
            for _ in range(10):
                pick = {v for v in A if rng.random() < .7}
                n += 1
                bad += has_cycle(graph([e for e, Z in gone if set(e) <= pick and not Z & pick]), L)
                caught += has_cycle(graph([e for e, Z in gone if set(e) <= pick]), L)
    report('Section 8.2, sampled deleted edges contain no member', n, bad, {'sets Z ignored': caught})


def test_rotations():
    n = bad = caught = 0
    gs = [A for A in small_graphs(5) if min(map(len, A.values())) >= 3]
    for seed in SEEDS:
        rng = random.Random(seed)
        for _ in range(60):
            k = rng.randrange(3)
            if k == 0:
                m = rng.randrange(5, 9)
                E = [(('a', i), ('b', j)) for i in range(3) for j in range(m)]
            elif k == 1:
                E = []
                for i in range(2):
                    E += itertools.combinations([(i, t) for t in range(4)], 2)
                E.append(((0, 0), (1, 0)))
            else:
                m = rng.randrange(7, 10)
                E = [e for e in itertools.combinations(range(m), 2) if rng.random() < .5]
            A = graph(E)
            while A and min(map(len, A.values())) < 3:
                A = induced(A, {v for v in A if len(A[v]) >= 3})
            if A:
                gs.append(connected_part(A))
    for A in gs:
        best = ()
        st = [(v,) for v in A]
        while st and len(best) < len(A):
            p = st.pop()
            if len(p) > len(best):
                best = p
            st += [p + (w,) for w in A[p[-1]] if w not in p]
        todo, seen, end = [best], {best}, {best[-1]: best}
        for p in todo:
            for w in sorted(A[p[-1]]):
                i = p.index(w)
                q = p[:i + 1] + p[:i:-1]
                if i < len(p) - 2 and q not in seen:
                    seen.add(q)
                    todo.append(q)
                    end.setdefault(q[-1], q)
            if len(seen) > 4000:
                break
        if len(seen) > 4000:
            continue
        n += 1
        R = set(end)
        N = {w for u in R for w in A[u]}
        bad += len(N - R) > 2 * len(R)
        caught += len(A[best[-1]]) > 2
        i = min(best.index(v) for v in R | N)
        bad += best[i] in R or any(p[:i + 1] != best[:i + 1] for p in seen)
        u = next(u for u in end if best[i] in A[u])
        bad += not (R | N | A[u]) <= set(end[u][i:])
    report('Section 8.3, rotations of a longest path', n, bad, {'R only the end of the first path': caught})


def test_two_levels():
    n = bad = caught = 0
    gs = list(small_graphs(5))
    for seed in SEEDS:
        rng = random.Random(seed)
        for _ in range(120):
            i, k = rng.randrange(1, 5), rng.randrange(2, 5)
            E = []
            for a in range(k):
                p = ['r'] + [(a, d) for d in range(i)]
                E += zip(p, p[1:])
                E += [((a, i - 1), ('y', y)) for y in range(rng.randrange(2, 5)) if rng.random() < .85]
            gs.append(connected_part(graph(E)))
    for i in (2, 3, 4, 5):
        E = [(j, (j + 1) % 10) for j in range(10)] + [(0, 5)]
        for a in range(0, 10, 2):
            p = ['r'] + [(a, d) for d in range(i - 1)] + [a]
            E += zip(p, p[1:])
        gs.append(graph(E))
    for A in gs:
        lens = {len(c) for c in cycles(A, 10)}
        for x in A:
            d = dist(A, x)
            for i in range(1, max(d.values())):
                B = graph([(u, v) for u, v in edges(A) if {d[u], d[v]} == {i, i + 1}])
                m = 0
                for c in cycles(B, 10):
                    ce = set(cedges(c))
                    if len(c) > m and any(v in B[u] and ed(u, v) not in ce for u, v in itertools.combinations(c, 2)):
                        m = len(c)
                for h in range(2, m // 2 + 1):
                    if i < h:
                        n += 1
                        bad += 2 * h not in lens
                    else:
                        caught += 2 * h not in lens
    report('Section 8.4, chorded cycle of length >= 2n between two levels', n, bad, {'levels i >= n': caught})


# ---------------------------------------------------------------- Lemma 7
def links(A, C, most):
    on, ce, out = set(C), set(cedges(C)), []
    for s in C:
        st = [(s,)]
        while st:
            p = st.pop()
            for w in A[p[-1]]:
                if w in on:
                    if s < w and (len(p) > 1 or ed(s, w) not in ce):
                        out.append(p + (w,))
                elif w not in p and len(p) < most:
                    st.append(p + (w,))
    return out


def arms(C, e, f):
    m = len(C)
    i = next(i for i in range(m) if ed(C[i], C[(i + 1) % m]) == e)
    D = [C[(i + 1 + k) % m] for k in range(m)]
    j = next(j for j in range(m - 1) if ed(D[j], D[j + 1]) == f)
    a, b = D[:j + 1], D[j + 1:][::-1]
    return (a, b) if len(a) >= len(b) else (b, a)


def test_shortest_cycles():
    st = Counter()
    gs = [A for A in small_graphs(5) if len(edges(A)) > 4][::4]
    for seed in SEEDS:
        rng = random.Random(seed)
        gs += [planted(rng) for _ in range(80)] + [long_ring(rng) for _ in range(330)]
    rng = random.Random(0)
    for A in gs:
        E = edges(A)
        if not 3 <= len(E) <= 30:
            continue
        cyc = cycles(A, len(A))
        thr = {e: [] for e in E}
        for c in cyc:
            for e in cedges(c):
                thr[e].append(c)
        for _ in range(5):
            e, f = rng.sample(E, 2)
            both = [c for c in thr[e] if f in cedges(c)]
            for even in (False, True):
                cs = [c for c in both if not even or len(c) % 2 == 0]
                if cs:
                    links_and_contacts(st, A, min(cs, key=len), e, f, rng)
            odd_cycle_claim(st, A, both, thr, e, f, rng)
            # (9.5)
            if len(E) > 2:
                e, g, h = rng.sample(E, 3)
                l1 = [len(c) for c in thr[e] if g in cedges(c)]
                l2 = [len(c) for c in thr[g] if h in cedges(c)]
                if l1 and l2:
                    l3 = [len(c) for c in thr[e] if h in cedges(c)]
                    st['mu'] += 1
                    st['mu bad'] += not l3 or min(l3) > min(l1) + min(l2) - 2
                    st['mu false'] += bool(l3) and min(l3) > min(l1) + min(l2) - 3
    for i in '1234':
        report('Claim 8, inequality (L%s)' % i, st['L' + i], st['L%s bad' % i], {'types ignored': st['L%s false' % i]} if i != '4'
               else {'nested links': st['L4 false']})
    report('Claim 8, (9.1) contacts of a point outside the cycle', st['con'], st['con bad'], {'parity ignored': st['con false']})
    report('Claim 10, index bound', st['O'], st['O bad'])
    report('Claim 10, even cycle from two arcs', st['arc'], st['arc bad'], {'even first cycle': st['arc false']})
    report('(9.5), chain step for two cycles', st['mu'], st['mu bad'], {'one less': st['mu false']})


def links_and_contacts(st, A, C, e, f, rng):
    a, b = arms(C, e, f)
    pos = {v: (0, i) for i, v in enumerate(a)}
    pos.update({v: (1, i) for i, v in enumerate(b)})
    info = []
    for p in links(A, C, 4):
        (x, i), (y, j) = sorted((pos[p[0]], pos[p[-1]]))
        t = len(p) - 1
        info.append((x, y, i, j, t, (i + j + t) % 2, set(p)))
        if x == y:
            st['L1'] += info[-1][5] == 0
            st['L1 bad'] += info[-1][5] == 0 and j - i > t
            st['L1 false'] += j - i > t
    if len(info) > 40:
        info = rng.sample(info, 40)
    for (x, y, i, j, t, ty, S), (x2, y2, i2, j2, t2, ty2, S2) in itertools.permutations(info, 2):
        if (x, y) != (x2, y2):
            continue
        apart = not S & S2
        if x != y:
            if apart and i < i2 and j > j2:
                v = i2 - i + j - j2 > t + t2
                st['L2'] += ty == ty2
                st['L2 bad'] += ty == ty2 and v
                st['L2 false'] += v
        else:
            if apart and i < i2 < j < j2:
                v = i2 - i + j2 - j > t + t2
                st['L3'] += ty == ty2 == 1
                st['L3 bad'] += ty == ty2 == 1 and v
                st['L3 false'] += ty != ty2 and v
            if ty == ty2 == 1:
                v = j - i + j2 - i2 > t + t2
                if i < j <= i2 and len(S & S2) == (j == i2):
                    st['L4'] += 1
                    st['L4 bad'] += v
                st['L4 false'] += apart and i < i2 < j2 < j and v
    on = set(C)
    for w in A:
        if w in on:
            continue
        d = dist(induced(A, (set(A) - on) | {w}), w)
        dw = {y: 1 + min((d[x] for x in A[y] if x in d), default=10 ** 6) for y in C}
        for arm in (a, b):
            for t in range(1, 5):
                near = [i for i, y in enumerate(arm) if dw[y] <= t]
                for par in (0, 1):
                    I = [i for i in near if (i + dw[arm[i]]) % 2 == par]
                    if I:
                        st['con'] += 1
                        st['con bad'] += I[-1] - I[0] > 2 * t
                st['con false'] += bool(near) and near[-1] - near[0] > 2 * t


def odd_cycle_claim(st, A, both, thr, e, f, rng):
    if not both:
        return
    a, b = arms(min(both, key=len), e, f)
    pool = [c for c in thr[e] if f not in cedges(c)]
    for C1 in rng.sample(pool, min(5, len(pool))):
        S, k = set(C1), len(C1)
        al = max(i for i, v in enumerate(a) if v in S)
        be = max(i for i, v in enumerate(b) if v in S)
        st['O'] += 1
        st['O bad'] += al + be > k - 1
        D = a[al:] + b[be:][::-1]
        i, j = C1.index(a[al]), C1.index(b[be])
        arcs = [[C1[(i + s * q) % k] for q in range((s * (j - i)) % k + 1)] for s in (1, -1)]
        even = [D + arc[::-1][1:-1] for arc in arcs if (len(D) + len(arc)) % 2 == 0]
        if k % 2:
            st['arc'] += 1
            st['arc bad'] += len(even) != 1 or any(
                len(set(c)) != len(c) or any(y not in A[x] for x, y in cedges(c)) for c in even)
        else:
            st['arc false'] += not even


def test_claim9():
    def sums(items):
        b = 1
        for it in items:
            b |= sum_or(b << x for x in it)
        return b

    def sum_or(it):
        r = 0
        for x in it:
            r |= x
        return r
    n = bad = caught = 0
    rng = random.Random(1)
    for p in range(2, 42, 2):
        g = p + 40
        for rep in range(4):
            beta = [(rng.randrange(p, 2 * p + 37, 2) if rep > 1 else p if rep else 2 * p + 36,) for _ in range(40)]
            top = 40 * g + 40 * p
            good = sums([(38, 40)] * g + beta)
            only = sums([(38,)] * g + beta)
            n += 1
            bad += not all(good >> x & 1 for x in range(800, top + 1, 2))
            caught += not all(only >> x & 1 for x in range(800, 38 * g + 40 * p + 1, 2))
    report('Claim 9, all even numbers from 800 on', n, bad, {'no cycles of length 42': caught})


def test_numbers():
    K = 3000
    bad = 0
    bad += not (Fr(K, 32) > 93 and 79 + 1 < 94)
    bad += 2 + 2 * (2 * 40 + 4 * 41 * K) != 984162
    bad += not 4 * (2 * 80 + 4 * 81 * K) + 2 < 4 * 10 ** 6
    bad += not Fr(1, 3) / (4 * 10 ** 6 + 1) >= Fr(1, 10 ** 8)
    bad += not (Fr(2000, 2) - 1 - Fr(2 * 2000, 375) >= Fr(2000, 3))
    for t in range(1, 81):
        bad += not Fr(K * (t + 1), 2) - 1 - 2 * t >= Fr(K, 2)
        bad += not Fr(K * (t + 1), 4) / (4 * (2 * t + 1)) >= Fr(K, 32)
    for i in range(1, 101):
        x = Fr(i, 100)
        W = -(-32 // x)
        J0 = -(-64 * W // x)
        bad += not (Fr(1, W) + Fr(2 * W, J0) <= x / 16)
        bad += not (1 + x) * (1 - x / 16) - x / 16 >= 1 + x / 2
        bad += not (1 - x / 16) * (1 + x / 2) >= 1
    for i in range(1, 51):
        x = Fr(i, 100)
        bad += not (1 / (1 - x) <= 1 + 2 * x and (1 + 2 * x) * (1 + x) <= 1 + 4 * x)
    report('numerical constants of Sections 4, 7 and 9', 561, bad)


# ---------------------------------------------------------------- Theorem 3
def sl2_system(q, f):
    """Lemma 14 for a prime q; f = coefficients of the monic polynomial, low ones first"""
    D = len(f) - 1
    els = list(itertools.product(range(q), repeat=D))

    def mul(a, b):
        r = [0] * (2 * D)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        for i in range(2 * D - 1, D - 1, -1):
            for k in range(D + 1):
                if k < D:
                    r[i - D + k] -= r[i] * f[k]
        return tuple(x % q for x in r[:D])
    add = lambda a, b: tuple((x + y) % q for x, y in zip(a, b))
    sc = lambda t, a: tuple(t * x % q for x in a)
    one, zero = (1,) + (0,) * (D - 1), (0,) * D
    X = ((0, 1) + (0,) * (D - 2)) if D > 1 else (-f[0] % q,)
    xm = {a: mul(X, a) for a in els}
    u1 = lambda g, t: (g[0], add(g[1], sc(t, g[0])), g[2], add(g[3], sc(t, g[2])))
    u2 = lambda g, t: (add(g[0], sc(t, xm[g[1]])), g[1], add(g[2], sc(t, xm[g[3]])), g[3])
    start = (one, zero, zero, one)
    seen, todo = {start}, [start]
    for g in todo:
        for h in (u1(g, 1), u2(g, 1)):
            if h not in seen:
                seen.add(h)
                todo.append(h)
    F = []
    for u in (u1, u2):
        name = {}
        F.append([name.setdefault(min(u(g, t) for t in range(q)), len(name)) for g in todo])
    return F, len(todo), len(todo) // q


def incidence(F, copies=1):
    return graph([(('P', p), (i, l, r)) for i in (0, 1) for p, l in enumerate(F[i]) for r in range(copies)])


def greedy_system(x, M, most, n, rng):
    """x points on 2M lines, no cycle of length <= 2n, at most `most` points on a line"""
    while True:
        F, on = ([], []), {(i, l): [] for i in (0, 1) for l in range(M)}
        while len(F[0]) < x:
            free = [l for l in range(M) if len(on[0, l]) < most]
            if not free:
                break
            l = rng.choice(free)
            near, front = {(0, l)}, [(0, l)]
            for _ in range(n - 1):
                front = [(i, F[i][p]) for c in front for p in on[c] for i in (0, 1) if (i, F[i][p]) not in near]
                near |= set(front)
            far = [h for h in range(M) if len(on[1, h]) < most and (1, h) not in near]
            if not far:
                break
            h = rng.choice(far)
            on[0, l].append(len(F[0]))
            on[1, h].append(len(F[0]))
            F[0].append(l)
            F[1].append(h)
        if len(F[0]) == x:
            return F


def test_theorem3():
    n = bad = 0
    for q, f in ((2, (1, 1)), (3, (2, 1)), (5, (4, 1)), (7, (6, 1)), (2, (1, 1, 1)), (3, (1, 0, 1)), (3, (2, 1, 1)), (2, (1, 1, 0, 1))):
        F, x, M = sl2_system(q, f)
        h = len(f) - 1
        n += 1
        bad += M * q != x or M > q ** (3 * h - 1) or girth(incidence(F)) < 8 * h
    report('Lemma 14, cycles of the incidence graph have length >= 8h', n, bad)
    F, x, M = sl2_system(3, (2, 1))
    report('Lemma 11, two copies of each line, n = 3', 1, has_cycle(incidence(F, 2), 6),
           {'three copies': int(has_cycle(incidence(F, 3), 6))})
    # Lemma 13 written out
    rng = random.Random(1)
    n = bad = caught = 0
    for m, g, M in ((2, 2, 12), (2, 3, 24), (3, 2, 30)):
        y = 2 * (m - 1) * M
        F = greedy_system((g - 1) * y, M, 4 * (g - 1) * (m - 1), m, rng)
        bad += girth(incidence(F)) <= 2 * m
        for system, true in ((F, True), (([p % M for p in range(len(F[0]))], [p % M for p in range(len(F[0]))]), False)):
            V = lambda i, side, t: (2 * i + side) * y + t
            col = {}
            for i in range(g):
                for side in (0, 1):
                    P = 0
                    for j in range(g):
                        if j == i:
                            continue
                        other = side if i < j else 1 - side
                        for t in range(y):
                            for cl in (0, 1):
                                for l in range(M):
                                    for r in range(m - 1):
                                        e = ed(V(i, side, (cl * M + l) * (m - 1) + r), V(j, other, t))
                                        assert e not in col
                                        col[e] = (i, (l - system[cl][P]) % M)
                            P += 1
                # Proposition 3 inside the group
                for u, v in itertools.combinations(range(2 * y), 2):
                    (bu, hu), (bv, hv) = divmod(u // (m - 1), 2), divmod(v // (m - 1), 2)
                    col[V(i, 0, u), V(i, 0, v)] = ('in', 0 if bu == bv else 1 + (bu if hu == hv else bv))
            N = 2 * g * y
            if len(col) != N * (N - 1) // 2:
                bad += 1
            by = {}
            for e, c in col.items():
                by.setdefault(c, []).append(e)
            if true:
                bad += len(by) > (g + 2) * M + 1
            for c, E in by.items():
                found = has_cycle(graph(E), 2 * m)
                if true:
                    n += 1
                    bad += found
                elif found:
                    caught += 1
                    break
    report('Lemma 13, colourings of complete graphs, all colours searched', n, bad, {'system with 4-cycles': caught})


if __name__ == '__main__':
    for t in (test_lemma_a, test_theorem4, test_colour_claim, test_lemma5, test_family3, test_deletion, test_rotations,
              test_two_levels, test_shortest_cycles, test_claim9, test_numbers, test_theorem3):
        t()
    print('FAILED' if failed else 'ALL TESTS PASSED')
    sys.exit(1 if failed else 0)
