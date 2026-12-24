#!/usr/bin/env python3
"""Checks for proof-cycles-explicit.md (parts 1-5) and proof-cycles-several.md (parts 6-9).
Standard library only. Usage: python3 -I cycles_side.py     all checks, then all planted faults; exit code 0 if
                                         every check passes and every planted fault is caught."""
import itertools, math, random, sys, time
from fractions import Fraction as Fr
from functools import lru_cache

# ---------- small tools ----------
def has_path(adj, u, v, L, used):
    """path with exactly L edges from u to v, avoiding the set used"""
    if L == 1: return v in adj[u]
    for w in adj[u]:
        if w != v and w not in used:
            used.add(w); r = has_path(adj, w, v, L-1, used); used.discard(w)
            if r: return True
    return False

def layers(adj, x):
    d = {x: 0}; Ls = [[x]]
    while Ls[-1]:
        nx = []
        for u in Ls[-1]:
            for w in adj[u]:
                if w not in d: d[w] = d[u]+1; nx.append(w)
        Ls.append(nx)
    return d, Ls

def maximal(n, N, mode, rnd):
    """maximal C_2n-free graph on N points; the mode chooses the order in which edges are tried"""
    adj = [set() for _ in range(N)]
    E = [(v, u) for u in range(N) for v in range(u)]; rnd.shuffle(E)
    if mode == 1: E.sort(key=lambda e: e[0] >= n-1)
    if mode == 2: E.sort(key=lambda e: not (e[0] == 0 or (e[0]-1)//(2*n-2) == (e[1]-1)//(2*n-2)))
    if mode == 3: E.sort(key=lambda e: (e[0]+e[1]) % 2 == 0)
    for u, v in E:
        if not has_path(adj, u, v, 2*n-1, {u}): adj[u].add(v); adj[v].add(u)
    return adj

# ---------- 1. Lemma A ----------
def lemma_A(fault=False, mmax=11):
    cases = bad = 0
    for m in range(4, mmax+1):
        for a in range(2, m//2+1):
            adj = [{(i+1) % m, (i-1) % m} for i in range(m)]; adj[0].add(a); adj[a].add(0)
            pairs = [set() for _ in range(m)]
            def walk(s, v, used, L):
                if L and s < v: pairs[L].add((1 << s) | (1 << v))
                for w in adj[v]:
                    if not used >> w & 1: walk(s, w, used | 1 << w, L+1)
            for s in range(m): walk(s, s, 1 << s, 0)
            even = sum(1 << i for i in range(0, m, 2)); full = (1 << m)-1
            for red in range(1, 1 << (m-1)):            # point m-1 blue, by symmetry
                for L in range(1, m):
                    cases += 1
                    exc = m % 2 == 0 and a % 2 == 1 and L % 2 == 0 and red in (even, full ^ even)
                    if fault: exc = False               # planted: the exception is forgotten
                    got = any(0 < (red & p) < p for p in pairs[L])
                    bad += got == exc
    return bad, f"{cases} cases"

# ---------- 2. Lemma B, q = 2, all graphs with at most 6 points ----------
def lemma_B(fault=False, vmax=6):
    q = 2; need = 2*q+1+(1 if fault else 0)             # planted: one point more is demanded
    cases = bad = 0
    for v in range(2, vmax+1):
        E = list(itertools.combinations(range(v), 2)); idx = {e: i for i, e in enumerate(E)}
        cyc = []
        for m in range(max(need, 4), v+1):
            for S in itertools.combinations(range(v), m):
                inner = sum(1 << idx[e] for e in itertools.combinations(S, 2))
                for p in itertools.permutations(S[1:]):
                    if p[0] < p[-1]:
                        c = (S[0],)+p
                        mask = sum(1 << idx[tuple(sorted((c[i], c[i-1])))] for i in range(m))
                        cyc.append((mask, inner & ~mask))
        for g in range(1 << len(E)):
            if bin(g).count("1") > q*(v-1):
                cases += 1
                bad += not any(g & c == c and g & r for c, r in cyc)
    return bad, f"{cases} graphs"

# ---------- 3. Lemma C, inequality (5.2), Theorem 1 on random maximal graphs ----------
def layer_bounds(fault=False):
    rnd = random.Random(7); cases = bad = 0; tight = [-99, -99]
    for n, Ns, rep in ((3, range(7, 23), 8), (4, range(9, 17), 4)):
        c = n-2 if fault else n-1                       # planted: n-2 in place of n-1
        for N in Ns:
            for r in range(rep):
                adj = maximal(n, N, r % 4, rnd)
                e = sum(map(len, adj))//2
                bad += e > bound(n, N)
                for x in range(N):
                    d, L = layers(adj, x)
                    L += [[]]*(n+2-len(L))
                    b = list(itertools.accumulate(map(len, L)))
                    ins = [sum(d[w] == i for u in L[i] for w in adj[u])//2 for i in range(n+1)]
                    out = [sum(d[w] == i+1 for u in L[i] for w in adj[u]) for i in range(n+1)]
                    for i in range(1, n):
                        if not L[i]: continue
                        s1 = ins[i]-c*(len(L[i])-1); s2 = out[i]-c*(len(L[i])+len(L[i+1])-1)
                        cases += 1; bad += (s1 > 0)+(s2 > 0)
                        tight = [max(tight[0], s1), max(tight[1], s2)]
                    for t in range(1, n+1):             # edges meeting the first t layers
                        bad += sum(ins[:t])+sum(out[:t]) > 2*c*b[t-1]+c*b[t]
    return bad, f"{cases} layers, largest (left - right) in (a), (b): {tight}"

# ---------- 4. Theorem 1 against known exact values ----------
def bound(n, N): return (n-1)**(1-1/n)*(N/2)**(1/n)*N+2*(n-1)*N
EXACT = {(3, 19): 44, (3, 20): 48, (3, 25): 61, (3, 26): 64,
         (4, 19): 63, (4, 20): 64, (4, 25): 84, (4, 26): 85}   # quoted from McKay's table
def exact_values(fault=False):
    bad = 0; worst = 0
    for (n, N), ex in EXACT.items():
        B = bound(n, N)
        if fault: B = (n-1)**(1-1/n)*(N/2)**(1/n)*N/4   # planted: weaker formula, no second term
        bad += ex > B; worst = max(worst, ex/B)
        bad += bound(n, N) > (n-1)*N**(1+1/n)+2*(n-1)*N
    # constructions: n-1 points joined to everything; copies of K_{2n-1} sharing one point
    for n in range(3, 30):
        for N in range(2*n, 1500, 7):
            q, r = divmod(N-1, 2*n-2)
            c = max((n-1)*(N-n+1)+(n-1)*(n-2)//2, q*(2*n-1)*(n-1)+r*(r+1)//2)
            bad += c > bound(n, N)
    return bad, f"8 exact values, largest ratio {worst:.3f}; constructions for n < 30"

# ---------- 5. Corollary 2 ----------
def corollary_2(fault=False):
    bad = cases = 0
    for k in range(1, 60):
        for n in range(3, 60):
            lo, hi = 1, 10**12                          # largest N allowed by (5.3)
            while lo < hi:
                mid = (lo+hi+1)//2
                if mid-1 <= 2*k*(n-1)*(mid**(1/n)+2): lo = mid
                else: hi = mid-1
            c = 2 if fault else 6                       # planted: 2kn in place of 6kn
            R = 2*k*(n-1)*((c*k*n)**(1/(n-1))+2)+2
            cases += 1; bad += lo+1 > R+1e-6
            if k >= 2: bad += 2*(k-1)*(n-1)+2 > R       # known lower bound
    R = 200*49*(30000**(1/49)+2)+2
    bad += math.floor(R) != 31696
    n = 10**7; bad += not 6 <= (2*5*(n-1)*((30*n)**(1/(n-1))+2)+2)/(5*n) < 6.001
    return bad, f"{cases} pairs (k,n); k=100, n=50 gives {math.floor(R)}"

# ---------- 6. The lower bounds, Theorem D ----------
def contains_union(adj, lens):
    """exact search for disjoint cycles with the given lengths. Points with equal neighbourhoods
    (open or closed) are interchangeable, so only the number of used points per class matters."""
    V = [v for v in adj if adj[v]]; cls = {}; of = {}
    for closed in (False, True):
        grp = {}
        for v in V:
            if v not in of: grp.setdefault(frozenset(adj[v] | {v}) if closed else frozenset(adj[v]), []).append(v)
        for g in grp.values():
            if len(g) > 1 or closed:
                i = len(cls); cls[i] = g
                for v in g: of[v] = i
    size = tuple(len(cls[i]) for i in range(len(cls)))
    nb = [[j for j in cls if (i != j and cls[j][0] in adj[cls[i][0]]) or
           (i == j and len(cls[i]) > 1 and cls[i][1] in adj[cls[i][0]])] for i in cls]
    sys.setrecursionlimit(10000)
    @lru_cache(None)
    def go(free, idx, start, cur, left):
        # cycle idx has begun in class start and stands in class cur; left more points are needed
        if cur < 0:
            if idx == len(lens): return True
            return any(free[i] and go(dec(free, i), idx, i, i, lens[idx]-1) for i in range(len(size)))
        if left == 0: return start in nb[cur] and go(free, idx+1, -1, -1, 0)
        return any(free[j] and go(dec(free, j), idx, start, j, left-1) for j in nb[cur])
    def dec(f, i): return f[:i]+(f[i]-1,)+f[i+1:]
    return go(size, 0, -1, -1, 0)

def f_of(a): return max(sum(a[:j])+a[j-1] for j in range(1, len(a)+1))

def block_colouring(a, kk, j, fault=None):
    m = len(a); p = sum(a[:j])-1; q = a[j-1]-1
    if fault == "hub": p += 1                           # planted: one point too many in D_i
    B = [[(i, "D", s) for s in range(p)]+[(i, "U", s) for s in range(q)] for i in range(kk)]
    pts = [v for b in B for v in b]; col = {}
    for x, y in itertools.combinations(pts, 2):         # x is in the earlier block, or in the same
        if x[0] < y[0]:
            same = x[1] == y[1]
            if fault == "rule": same = True             # planted: colour i for every pair i < i'
            col[x, y] = x[0] if same else y[0]
        else:
            px, py = (B[x[0]].index(z)//(a[0]-1) for z in (x, y))
            col[x, y] = ("in",) if px == py else ("cross", min(px, py))
    return pts, col

def check_colouring(fault=None):
    bad = 0; cases = []
    for a, kk in (((2, 2), 4), ((3, 2), 4), ((4, 2), 4), ((3, 3), 4), ((2, 2, 2), 5), ((4, 3, 2), 4), ((5,), 3), ((5, 2, 2), 4)):
        m = len(a); js = [j for j in range(1, m+1) if sum(a[:j])+a[j-1] == f_of(a)]
        for j in js:
            pts, col = block_colouring(a, kk, j, fault)
            C = set(col.values())
            if fault is None:
                bad += len(pts) != kk*(f_of(a)-2)
                r = -(-(f_of(a)-2)//(a[0]-1))
                bad += r > 2*m or len([c for c in C if isinstance(c, tuple)]) > r
            for c in C:
                adj = {v: set() for v in pts}
                for (x, y), cc in col.items():
                    if cc == c: adj[x].add(y); adj[y].add(x)
                bad += contains_union(adj, tuple(2*x for x in a))
            cases.append((a, kk, j))
    return bad, f"{len(cases)} colourings"

def cover_colouring(fault=False):
    """Theorem D(a): k-1 sets of n-1 points and one of 2n-1 points"""
    bad = cases = 0
    for a in ((2,), (3,), (2, 2), (3, 2), (2, 2, 2), (3, 3), (4, 2)):
        for k in (1, 2, 3):
            n = sum(a); size = n if fault else n-1          # planted: n points in each D_i
            part = [i for i in range(k-1) for _ in range(size)]+[k-1]*(2*n-1)
            if not fault: bad += len(part) != (k+1)*(n-1)+1
            for c in range(k):
                adj = {v: set() for v in range(len(part))}
                for x, y in itertools.combinations(adj, 2):
                    if min(part[x], part[y]) == c: adj[x].add(y); adj[y].add(x)
                bad += contains_union(adj, tuple(2*x for x in a))
            cases += 1
    for k in range(10, 400):                                # D(c) from D(a) and D(b), exact integers
        for a in ((2,), (7,), (2,)*5, (9, 2, 2), (50,)+(2,)*200, (3,)*40, (40, 30, 20)):
            n = sum(a); F = f_of(a); r = -(-(F-2)//(a[0]-1))
            low = max((k+1)*(n-1)+2, (k-r)*(F-2)+1 if k > r else 0)
            x = (k-3)*(F-2)+1-low            # need x <= 2 sqrt(k) (F-2)
            cases += 1; bad += x > 0 and x*x > 4*k*(F-2)**2
    return bad, f"{cases} cases"

def search_selftest(fault=False):
    """the search itself, against graphs where the answer is known, and against a plain search"""
    def K(p, q): return {**{("l", i): {("r", s) for s in range(q)} for i in range(p)}, **{("r", s): {("l", i) for i in range(p)} for s in range(q)}}
    def Kn(v): return {i: set(range(v))-{i} for i in range(v)}
    T = [(K(4, 9), (4, 4), True), (K(3, 9), (4, 4), False), (K(5, 5), (6, 4), True), (K(5, 4), (6, 4), False),
         (Kn(8), (4, 4), True), (Kn(7), (4, 4), False), (Kn(10), (6, 4), True)]
    if fault: T.append((K(3, 9), (4, 4), True))
    bad = sum(contains_union(g, l) != r for g, l, r in T)
    rnd = random.Random(3)
    for _ in range(150):
        adj = {i: set() for i in range(8)}
        for x, y in itertools.combinations(range(8), 2):
            if rnd.random() < 0.45: adj[x].add(y); adj[y].add(x)
        def quads(S): return any(c[1] in adj[c[0]] and c[2] in adj[c[1]] and c[3] in adj[c[2]] and c[0] in adj[c[3]] for c in itertools.permutations(S))
        want = any(0 in S and quads(S) and quads([v for v in range(8) if v not in S]) for S in itertools.combinations(range(8), 4))
        bad += contains_union(adj, (4, 4)) != want
    return bad, f"{len(T)+150} graphs"

# ---------- 7. Section 3 (Lemma 1), exact fractions ----------
def rand_graph(rnd, v, p):
    adj = {i: set() for i in range(v)}
    for x, y in itertools.combinations(range(v), 2):
        if rnd.random() < p: adj[x].add(y); adj[y].add(x)
    return adj

def cycles(adj, L):
    """all cycles with L edges, each once, as tuples of points"""
    res = []
    def go(path):
        for w in adj[path[-1]]:
            if len(path) == L:
                if w == path[0] and path[1] < path[-1]: res.append(tuple(path))
            elif w > path[0] and w not in path: go(path+[w])
    for v in adj: go([v])
    return res

def key_step(fault=False):
    """if y has sum at least 1 on every C_2a, the edges with y_u + y_v < 1/a contain no C_2a"""
    rnd = random.Random(11); bad = cases = few = 0
    for _ in range(1500):
        v = rnd.choice((7, 8, 9)); a = rnd.choice((2, 2, 3)); adj = rand_graph(rnd, v, rnd.uniform(.3, .8))
        C = cycles(adj, 2*a)
        if not C: continue
        y = [Fr(rnd.choice((0, 1, 1, 2, 3, 8))) for _ in range(v)]
        low = min(sum(y[p] for p in c) for c in C)
        if low == 0: continue
        y = [t/low for t in y]; cases += 1                  # now the least sum on a cycle is exactly 1
        lim = Fr(3, 2*a) if fault else Fr(1, a)             # planted: 1.5/a in place of 1/a
        sub = {p: {q for q in adj[p] if y[p]+y[q] < lim} for p in adj}
        few += any(sub.values()); bad += bool(cycles(sub, 2*a))
    return bad, f"{cases} graphs, {few} with such edges"

def half_covers(fault=False):
    """Case I: from any fractional cover of the edges with y_u + y_v >= 1-eps to values 0, 1/2, 1"""
    rnd = random.Random(12); bad = cases = 0; vals = (0, 2) if fault else (0, 1, 2)   # planted: only 0 and 1
    for _ in range(600):
        v = rnd.randint(4, 7); adj = rand_graph(rnd, v, rnd.uniform(.3, .9)); eps = Fr(1, rnd.choice((10, 20)))
        y = [Fr(rnd.choice((0, 3, 4, 5, 5, 6, 10)), 10) for _ in range(v)]
        good = [(p, q) for p in adj for q in adj[p] if p < q and y[p]+y[q] >= 1-eps]
        best = min(sum(Y) for Y in itertools.product(vals, repeat=v) if all(Y[p]+Y[q] >= 2 for p, q in good))
        cases += 1; bad += Fr(best, 2) > sum(y)/(1-eps)
    return bad, f"{cases} graphs"

def step_law(fault=False):
    """one step of the process: all outcomes with exact probabilities"""
    rnd = random.Random(13); bad = cases = 0
    while cases < 25:
        v = 8; adj = rand_graph(rnd, v, .75); C = cycles(adj, 4)
        pairs = [(c, d) for c in C for d in C if not set(c) & set(d)]
        if not pairs: continue
        x = {}                                              # weights of cycles, load 1 at every point, total 2
        for _ in range(3):
            for c in rnd.choice(pairs): x[c] = x.get(c, 0)+Fr(1, 3)
        nu = sum(x.values()); q = min(Fr(9, 10), 1/nu*Fr(rnd.randint(10, 15), 10)); P = Fr(rnd.randint(3, 10), 10)*(1-q)
        inC = [sum(w for c, w in x.items() if u in c)/nu for u in range(v)]
        r = [q if fault else (q-p)/(1-p) for p in inC]      # planted: the correction is forgotten
        law = {}
        for c, w in x.items():
            rest = [u for u in range(v) if u not in c]
            for bits in itertools.product((0, 1), repeat=len(rest)):
                pr = w/nu; S = sum(1 << u for u in c)
                for u, b in zip(rest, bits):
                    pr *= r[u] if b else 1-r[u]; S |= b << u
                law[S] = law.get(S, 0)+pr
        cases += 1; bad += sum(law.values()) != 1
        both = lambda u, t: sum(w for c, w in x.items() if u in c and t in c)/nu
        for u in range(v):
            bad += sum(p for S, p in law.items() if S >> u & 1) != q
            bad += sum(both(u, t) for t in range(v) if t != u) > 4*q
            for t in range(u):
                D = [(p, (q-(S >> u & 1))*(q-(S >> t & 1))/P**2) for S, p in law.items()]
                bad += sum(p*d for p, d in D) > (both(u, t)+3*q*q)/P**2
                bad += sum(p*abs(d) for p, d in D) > (both(u, t)+6*q*q)/P**2
    return bad, f"{cases} graphs with 8 points, all outcomes listed"

def constants(fault=False):
    bad = cases = 0
    for i in range(1, 1001):
        e = Fr(i, 10000); rho = e**(9 if fault else 11)/10**6   # planted: eps^9 in place of eps^11
        K = 2/e**3; l = 1/e; cases += 1; Pm = 1-1/((1-e)*(1+2*e))
        ok = [math.log(2/e) <= 1/e, (1+2*e)/(K*e) <= e**2, (1+2*e)/(1-e) <= 1+4*e, Pm >= e/2, 2*rho/e <= Fr(1, 2),
              4*(3*rho/e**3+6*rho/e) <= 16*rho/e**3, 16*(6+24/e) <= 400/e, 4*(2/e**3+12/e) <= 12/e**3,
              (128000/e**10+40000/e**7+120/e**6)*rho*l <= Fr(1, 5), (1-Fr(3, 10)*e)/(1+e/10) >= 1-Fr(4, 10)*e,
              4*rho/e**4 <= Fr(6, 10)*e*Pm*(1+2*e), 4*Fr(213, 100)**2 >= 18,
              (1+10*e)*(1-Fr(213, 100)*e) >= 1+Fr(57, 10)*e]
        bad += not all(ok)
    return bad, f"{cases} values of eps"

# ---------- 8. Section 4: adding up the colours ----------
def colour_sum(fault=False):
    """largest number of points with values Y_c in {0,1/2,1}, sum at most n for each colour, and no bad pair"""
    def largest(k, n):
        cols = list(itertools.product((0, 1, 2), repeat=k)); best = 0
        def rec(i, left, chosen):
            nonlocal best
            best = max(best, len(chosen))
            for j in range(i, len(cols)):
                c = cols[j]
                if all(x <= y for x, y in zip(c, left)) and all(any(x+y >= 2 for x, y in zip(c, d)) for d in chosen):
                    rec(j, [y-x for x, y in zip(c, left)], chosen+[c])
        rec(0, [2*n]*k, []); return best
    res = [(k, n, largest(k, n)) for k, n in ((1, 2), (1, 3), (1, 5), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2))]
    return sum(b > (k if fault else k+1)*n+1 for k, n, b in res), f"(k, n, points): {res}"   # planted: kn+1

# ---------- 9. Section 5: arithmetic of Theorem C ----------
def arithmetic(fault=False):
    bad = cases = 0; rnd = random.Random(5)
    c = 1 if fault else 3                               # planted: 1 + sqrt(eps) in place of 1 + 3 sqrt(eps)
    for _ in range(20000):
        m = rnd.randint(1, 6); a = sorted((rnd.randint(2, 10**rnd.randint(1, 5)) for _ in range(m)), reverse=True)
        eps = 10**rnd.uniform(-6, -2); s = math.sqrt(eps); f = f_of(a); n = sum(a); mu = n/a[0]
        k = math.ceil(512*mu**4/eps**3*rnd.uniform(1, 50))
        N = math.floor((1+c*s)*k*f)+1
        cases += 1
        bad += not (2*a[0] <= f <= n+a[0] and n < f)
        bad += N > 4*(mu+1)*k*a[0]
        bad += N < 1024*n**4/(eps**3*a[0]**3)
        bad += any(sum(a[:j-1])+2*a[j-1] > f for j in range(1, m+1))
        delta = eps*a[0]/(4*n); h = 8*n/delta
        bad += h*h/2 > eps*a[0]*N/2*(1+1e-9)
        bad += abs(2*n*delta*N/(eps*a[0]*N/2)-1) > 1e-9
        bad += (1-2*s)*N <= (1+eps)*k*f+1               # Case 2 must be contradictory
        bad += N <= (1+s)*k*f and not fault             # Case 1
    return bad, f"{cases} random parameter sets"

if __name__ == "__main__":
    t0 = time.time(); ok = True
    checks = [("Lemma A", lemma_A, True), ("Lemma B", lemma_B, True), ("Lemma C and (5.2)", layer_bounds, True),
              ("Theorem 1, known values", exact_values, True), ("Corollary 2", corollary_2, True),
              ("search self-test", search_selftest, True), ("several: Theorem D(a), (c)", cover_colouring, True),
              ("several: Theorem D(b), block size", check_colouring, "hub"), ("several: Theorem D(b), colour rule", check_colouring, "rule"),
              ("several: key step", key_step, True), ("several: covers 0, 1/2, 1", half_covers, True),
              ("several: one step of the process", step_law, True), ("several: constants", constants, True),
              ("several: adding up the colours", colour_sum, True), ("several: arithmetic of Theorem C", arithmetic, True)]
    for name, fn, fault in checks:
        b, info = fn(); bf, _ = fn(fault)
        good = b == 0 and bf > 0; ok &= good
        print(f"{'ok ' if good else 'BAD'} {name}: {b} failures ({info}); planted fault: {bf} failures [{time.time()-t0:.1f}s]", flush=True)
    print("ALL OK" if ok else "PROBLEM"); sys.exit(not ok)
