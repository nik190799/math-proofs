#!/usr/bin/env python3
"""Checks for proof-cycles-hosts.md. Standard library only.
Usage: python3 -I cycles_hosts.py     all checks, each followed by a planted fault; exit code 0 if
                                      every check passes and every planted fault is caught.
Colours are searched completely for a cycle of length 2n, but only for small hosts."""
import collections, itertools, math, random, sys, time
from fractions import Fraction as Fr

# ---------- search ----------
def has_cycle(adj, L):
    """exact: does the graph contain a cycle with L edges? (all paths from each root, cut by distance)"""
    adj = {v: set(a) for v, a in adj.items()}
    for root in list(adj):
        dist = {root: 0}; front = [root]
        while front:
            nxt = []
            for v in front:
                if dist[v] < L//2:
                    for w in adj[v]:
                        if w not in dist: dist[w] = dist[v]+1; nxt.append(w)
            front = nxt
        used = {root}
        def go(v, left):
            if left == 1: return root in adj[v]
            for w in adj[v]:
                if w in used or dist.get(w, L) > left-1: continue
                used.add(w)
                if go(w, left-1): return True
                used.discard(w)
            return False
        if go(root, L): return True
        for w in adj[root]: adj[w].discard(root)
        del adj[root]
    return False

def graph(edges):
    adj = {}
    for u, v in edges: adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    return adj

def classes(col):
    by = collections.defaultdict(list)
    for e, c in col.items(): by[c].append(e)
    return by

def mono(col, n): return any(has_cycle(graph(E), 2*n) for E in classes(col).values())

def star_forest(E):
    d = collections.Counter(x for e in E for x in e)
    return all(d[u] == 1 or d[v] == 1 for u, v in E)

def search_selftest(fault):
    rnd = random.Random(1); bad = 0
    for _ in range(300):
        N = rnd.randint(4, 7); p = rnd.random()
        E = {(u, v) for u, v in itertools.combinations(range(N), 2) if rnd.random() < p}
        for L in (4, 6):
            slow = any(all(tuple(sorted((c[i], c[i-1]))) in E for i in range(L)) for c in itertools.permutations(range(N), L))
            bad += has_cycle(graph(E), L+fault) != slow     # planted: the wrong length is searched
    return bad, "300 random graphs, against a plain search"

# ---------- 3.1 and 3.2 ----------
def orient(p, q, s):
    """set of the edges (i,j) of K_{p,q} directed from the p-side to the q-side"""
    if q <= s: return {(i, j) for i in range(p) for j in range(q)}
    if p <= s: return set()
    return {(i, (i*s+t) % q) for i in range(p) for t in range(s)}

def forests(g, s, p, q):
    """the colouring of 3.2 for K_{gp,gq}; None if some outdegree is larger than s"""
    O = orient(p, q, s); col = {}; cnt = collections.Counter()
    for c, d, i, j in itertools.product(range(g), range(g), range(p), range(q)):
        u, v = ("a", c*p+i), ("b", d*q+j)
        if c == d: col[u, v] = ("extra", i if p <= q else j); continue
        tail, group = (u, d) if (i, j) in O else (v, c)
        x = cnt[tail, group]; cnt[tail, group] += 1
        if x >= s: return None
        col[u, v] = (group, x)
    return col

def forests_check(fault):
    bad = cases = 0
    for s, p, q in itertools.product(range(1, 5), range(1, 10), range(1, 13)):
        ok = p*q <= s*(p+q)
        if fault: ok = not ok and p*q <= (s+1)*(p+q)        # planted: the condition is weakened
        if not ok: continue
        for g in (1, 2, 3):
            cases += 1; col = forests(g, s, p, q)
            if col is None: bad += 1; continue
            by = classes(col)
            bad += len(by) > g*s+min(p, q) or not all(map(star_forest, by.values()))
    return bad, f"{cases} parameter sets"

def blow_two(col, A, B, m):
    return {(("a", x), ("b", y)): col[("a", x//m), ("b", y//m)] for x in range(A) for y in range(B)}

def two_parts(fault):
    bad = cases = 0
    for g, s, p, q in ((1,1,1,5), (2,1,2,2), (3,1,2,2), (2,2,3,6), (2,2,4,4), (2,3,4,12), (1,2,3,6), (3,1,1,4)):
        for n in (2, 3, 4):
            m = n if fault else n-1                         # planted: blocks of n points
            if g*p*g*q*m*m > 1600: continue
            cases += 1; bad += mono(blow_two(forests(g, s, p, q), g*p*m, g*q*m, m), n)
    for k in (1, 2, 3):                                     # 3.1
        for n in (2, 3):
            m = n if fault else n-1
            cases += 1; bad += mono({(("a", a), ("b", b)): a//m for a in range(k*m) for b in range(9)}, n)
    return bad, f"{cases} colourings"

# ---------- 3.3 ----------
def below(k, m, A, B):
    """exact test of AB/(A+B) <= (k - 4 sqrt k) m"""
    x = k*m*(A+B)-A*B                                       # need x >= 4 sqrt(k) m (A+B)
    return x >= 0 and x*x >= 16*k*(m*(A+B))**2

def choice(fault):
    rnd = random.Random(2); bad = cases = 0
    for k in list(range(17, 300))+[400, 1000, 1024, 1025, 5000, 10**4, 10**4+1, 10**6]:
        for n in (2, 3, 7, 50):
            m = n-1; h = math.isqrt(k-1)+1; g = h-2; s = k//h; lam = (k-4*math.sqrt(k))*m
            tops = [k*m+1, k*m+2]+[rnd.randint(k*m+1, max(k*m+1, int(2*lam))) for _ in range(12)]
            for A in tops:
                if A <= lam: continue
                lim = int(lam*A/(A-lam))
                for B in {lim-1, lim, lim+1, A, rnd.randint(A, max(A, lim))}:
                    if fault: B = 2*B                       # planted: the second side is twice too large
                    elif not below(k, m, A, B): continue
                    if B < A: continue
                    p = -(-A//(g*m)); q = -(-B//(g*m)); cases += 1
                    bad += not (p*q <= s*(p+q) and g*s+p <= k and g >= 3 and s >= 1)
    # complete colourings with the numbers of 3.3
    for k, n, A, B in ((100, 2, 101, 147), (100, 2, 118, 122)):
        if fault: break
        m = n-1; h = math.isqrt(k-1)+1; g = h-2; s = k//h
        assert below(k, m, A, B)
        col = blow_two(forests(g, s, -(-A//(g*m)), -(-B//(g*m))), A, B, m)
        bad += len(classes(col)) > k or mono(col, n)
    return bad, f"{cases} shapes; K_(101,147) and K_(118,122) coloured completely with at most 100 colours"

# ---------- Theorem A(c), n = 2, k = 2 ----------
def long_side(fault):
    """K_{3,7} is forced, K_{3,6} is not (n = 2, k = 2). A colouring is a list of rows in {0,1}^3."""
    rows = list(itertools.product(range(2), repeat=3))
    pairs = [{(r[i], i, j) for i in range(3) for j in range(i) if r[i] == r[j]} for r in rows]
    def forced(B, start, used):
        if B == 0: return False
        return all(pairs[i] & used or forced(B-1, i, used | pairs[i]) for i in range(start, len(rows)))
    a, b = forced(7-fault, 0, frozenset()), forced(6, 0, frozenset())   # planted: 6 in place of 7
    return (not a)+b, "all colourings of K_(3,7) and K_(3,6)"

# ---------- 2.1 and the proof of Theorem B(a) ----------
def e_multi(parts): S = sum(parts); return Fr(S*S-sum(x*x for x in parts), 2)

def cutting(fault):
    rnd = random.Random(3); bad = cases = 0
    for _ in range(60000):
        K = rnd.randint(2, 40); eps = Fr(rnd.choice((1, 2, 3, 5, 10, 19, 20)), 20)
        T = math.ceil(4*K/eps)
        if fault: T = math.ceil(2*K)                        # planted: cut down to 2K points
        r = rnd.random()
        if r < .3: parts = [rnd.randint(1, 5*T)]+[1]*rnd.randint(K, 3*K)
        elif r < .4: parts = [1]*rnd.randint(2*K, 3*T)
        elif r < .7: parts = [rnd.randint(1, T) for _ in range(rnd.randint(2, 12))]
        else: parts = [rnd.randint(1, 3*T) for _ in range(rnd.randint(2, 4))]
        N = sum(parts)
        if e_multi(parts) <= (1+eps)*K*N: continue
        if len(parts) == 2:                                 # 2.1
            x, y = min(parts[0], T), min(parts[1], T); cases += 1
            bad += not Fr(x*y, x+y) > (1+eps/3)*K
        if N <= 2*T: continue
        N1 = max(parts)
        if N1 >= T: x, y = T, min(N-N1, T)
        else:
            a = N1 if 3*N1 >= N else 0
            for z in parts:
                if 3*a >= N: break
                a += z
            x, y = min(a, T), min(N-a, T)
        cases += 1; bad += not Fr(x*y, x+y) > (1+eps/3)*K
    return bad, f"{cases} hosts"

# ---------- constants of 2.2 and 4.2 ----------
def constants(fault):
    bad = cases = 0
    top = 1e13 if fault else 1e16                           # planted: a smaller C'
    for i in range(1, 400):
        eps = 10**(-(i-1)/100); C2 = 243e11/eps**5
        for lk in (math.log(2), 1, 3, 10, 100, 1e4, 1e8):
            n0 = top/eps**6*lk
            for ln in (math.log(n0), math.log(n0)+3, 2*math.log(n0)):
                cases += 1; bad += math.log(C2*(math.log(10/eps)+lk+ln)) > ln
    for k in (91500, 10**5, 10**6, 10**9, 10**15, 10**40):
        L = math.log(k); assert k > 8000*L
        d = (5 if fault else 20)*(L/k)**(1/3)               # planted: 5 in place of 20
        f = 4*k/d+1; r = math.ceil((1-d)*k+3+128*L)
        cases += 1; bad += r+9*(2*L)**(1/3)*r**(2/3) >= k-1 or f >= k*k or r < 64*math.log(f)
    return bad, f"{cases} sample values"

# ---------- 4.1 ----------
def orientation(V, E, r):
    """orientation with all outdegrees at most r, by augmenting paths; None if there is none"""
    out = {v: set() for v in V}
    for u, v in E:
        if len(out[v]) < len(out[u]): u, v = v, u
        out[u].add(v)
        if len(out[u]) <= r: continue
        par = {u: None}; Q = collections.deque([u]); t = None
        while Q:
            x = Q.popleft()
            if len(out[x]) < r: t = x; break
            for y in out[x]:
                if y not in par: par[y] = x; Q.append(y)
        if t is None: return None
        while par[t] is not None: x = par[t]; out[x].discard(t); out[t].add(x); t = x
    return out

def split(out, g, s, rnd, fault=False, tries=300):
    """groups at random, then the colours of 4.1; None if no choice of groups worked"""
    for _ in range(tries):
        gr = {v: rnd.randrange(g) for v in out}
        if all(max(collections.Counter(gr[w] for w in out[v]).values(), default=0) <= s for v in out): break
    else: return None
    col = {}; inner = [{} for _ in range(s)]
    for v in out:
        c = collections.Counter()
        for w in out[v]:
            i = c[gr[w]]; c[gr[w]] += 1
            if gr[w] != gr[v]: col[v, w] = (gr[w], i)
            else: inner[i][v] = w
    for i, F in enumerate(inner):
        nb = graph(F.items()); left = {v: set(a) for v, a in nb.items()}; order = []
        while left:
            v = min(left, key=lambda z: len(left[z])); assert len(left[v]) <= 2
            order.append(v)
            for w in left.pop(v): left[w].discard(v)
        aux = {}
        for v in reversed(order): aux[v] = min({0, 1, 2}-{aux[w] for w in nb[v] if w in aux})
        for v, w in F.items(): col[v, w] = ("in", i, 0 if fault else aux[w])   # planted: no auxiliary colours
    return col

def splitting(fault):
    rnd = random.Random(4); bad = 0; info = []
    for V, p in ((30, .5), (60, .3), (60, .9), (250, .5), (500, .98)):
        E = [e for e in itertools.combinations(range(V), 2) if rnd.random() < p]
        r = math.ceil(len(E)/V)
        while (out := orientation(range(V), E, r)) is None: r += 1
        u = (math.log(V)/r)**(1/3); g = math.ceil(1/u); s = math.floor((1+3*math.sqrt(g*math.log(V)/r))*r/g)
        col = split(out, g, s, rnd, fault)
        if col is None: bad += 1; continue
        by = classes(col)
        bad += len(col) != len(E) or len(by) > (g+3)*s or not all(map(star_forest, by.values()))
        info.append(len(by))
    return bad, f"5 random graphs with up to 500 points, numbers of forests {info} (r is smaller than 64 log f here)"

# ---------- 4.2 ----------
def host(parts):
    lab = [i for i, x in enumerate(parts) for _ in range(x)]
    return lab, [(u, v) for u, v in itertools.combinations(range(len(lab)), 2) if lab[u] != lab[v]]

def claim(fault):
    rnd = random.Random(5); bad = cases = 0; worst = -9
    for _ in range(1200):
        m = rnd.randint(1, 6); f = rnd.randint(2, 8); left = f*m; parts = []
        while left:
            x = min(left, rnd.choice((1, 1, 2, 3, m, m+1, 2*m, 2*m-1, 3*m+1))); parts.append(x); left -= x
        if len(parts) < 2: continue
        rnd.shuffle(parts); lab, _ = host(parts)
        J = [[i != j and len(set(lab[i*m:i*m+m]+lab[j*m:j*m+m])) > 1 for j in range(f)] for i in range(f)]
        rho = max(Fr(sum(J[i][j] for i, j in itertools.combinations(S, 2)), len(S)) for z in range(1, f+1) for S in itertools.combinations(range(f), z))
        diff = rho-e_multi(parts)/(m*m*f); worst = max(worst, diff); cases += 1
        bad += diff > (0 if fault else 2)                   # planted: no allowance at all
    return bad, f"{cases} hosts, largest excess {float(worst):.2f} (allowed: 2)"

def many_parts(fault):
    rnd = random.Random(6); bad = cases = 0
    for _ in range(150):                                    # case 1
        n = rnd.randint(2, 4); k = rnd.randint(2, 4); V1 = rnd.randint(1, 7)
        R = left = rnd.randint(1, (k-1)*(n-1)); parts = [V1]
        while left: x = min(left, rnd.randint(1, V1)); parts.append(x); left -= x
        m = n if fault else n-1                             # planted: sets of n points
        col = {}
        for u, v in host(parts)[1]:                         # u < v; the points of V_1 come first
            j = (v-V1)//m; i = (u-V1)//m if u >= V1 else None
            col[u, v] = "inside" if i == j else j if i is None else min(i, j)
        cases += 1; bad += len(classes(col)) > k or mono(col, n)
    for parts, m in (((5,4,4,3,3,2,2,1), 2), ((1,)*16, 2), ((7,5,5,4,3), 3), ((2,)*9, 3), ((9,)+(1,)*9, 3)):   # case 2
        lab, E = host(parts); f = len(lab)//m; n = m if fault else m+1
        FE = sorted({(u//m, v//m) for u, v in E if u//m != v//m}); r = 1
        while (out := orientation(range(f), FE, r)) is None: r += 1
        for g in (2, 3):
            s = 1
            while (c := split(out, g, s, rnd)) is None: s += 1
            c = {tuple(sorted(e)): x for e, x in c.items()}
            col = {(u, v): c[u//m, v//m] if u//m != v//m else "inside" for u, v in E}
            cases += 1; bad += mono(col, n)
    return bad, f"{cases} hosts (150 for case 1, 10 for case 2)"

if __name__ == "__main__":
    t0 = time.time(); ok = True
    for name, fn in (("search, self-test", search_selftest), ("3.2 star forests", forests_check), ("3.1, 3.2 colourings", two_parts),
                     ("3.3 choice of g, s, p, q", choice), ("Theorem A(c), smallest case", long_side), ("2.1, B(a) cutting down", cutting),
                     ("constants of 2.2 and 4.2", constants), ("4.1 splitting", splitting), ("4.2 claim", claim), ("4.2 colourings", many_parts)):
        b, info = fn(False); bf, _ = fn(True); good = b == 0 and bf > 0; ok &= good
        print(f"{'ok ' if good else 'BAD'} {name}: {b} failures ({info}); planted fault: {bf} failures [{time.time()-t0:.1f}s]", flush=True)
    print("ALL OK" if ok else "PROBLEM"); sys.exit(not ok)
