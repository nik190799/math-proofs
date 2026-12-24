"""Checks for proof-cycles-long.md.   Run:  python3 -I cycles_long.py      (standard library only, about two minutes)
Exit code 0 only if every check passes AND every planted fault is caught.
 1 Lemma A        exhaustive for cycles with a chord on at most 12 points
 2 Lemma B        brute force: all graphs on 6 points, random graphs on 7 and 8; and the construction in the proof of Proposition 6
 3 Lemma C        random trees, all depths, including the exceptional case
 4 Constants      conditions (K1)-(K10), the bounds of 3.1, the failure budgets, the count of 8.6, the constant of Corollary 2, on a grid
 5 Tools          Chernoff, (4.1) on exact binomials; (4.2) and the Chain Lemma by exact enumeration on small cases
 6 Section 8      peeling, the sets Q_i and the stopping index on small random labelled graphs
 7 Whole construction on graphs with up to about 4000 points and toy constants: attempts with colours (types GROW, FEW, MANY, forced failures),
                  Res, H, T_0, peeling, Q_i, Z, T_1, F, and a cycle of length exactly 2n for an n fixed in advance.
                  A separate verifier that sees only the edge list, the length and the cycle judges the result.
 8 Lower bounds   colouring of Proposition 3; counting and condition of Proposition 11
What 7 does not test: the constants of the theorem are far out of reach, so the toy constants are not covered by the estimates of the proof.
Points that miss a parent in Res or Z are deleted in most of these runs (in the proof there are none); in the runs called "strict"
Res and Z are redrawn until no point misses one, as in the proof. The densest subgraph is replaced by a subgraph of large minimum degree.
Nothing here tests the probability estimates or the numbers of lost edges of Sections 7 and 8 at realistic sizes."""
import sys, math, random, itertools, collections, time
from collections import Counter, deque
T0 = time.time(); results = []
def report(name, ok, info=''):
    results.append(bool(ok)); print(f"[{time.time()-T0:5.1f}s] {'ok  ' if ok else 'FAIL'} {name}  {info}", flush=True)
def caught(name, k, info=''): report('planted fault: '+name, k > 0, f'caught {k} times {info}')
def reach(adj, s, banned=()):
    seen = {s}; todo = [s]
    while todo:
        for y in adj[todo.pop()]:
            if y not in seen and y not in banned: seen.add(y); todo.append(y)
    return seen
def biconnected(adj):
    V = list(adj)
    return len(V) > 2 and len(reach(adj, V[0])) == len(V) and all(len(reach(adj, next(u for u in V if u != v), {v})) == len(V)-1 for v in V)
def graph_of(edges):
    adj = {}
    for u, v in edges: adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    return adj

# ---------- 1 Lemma A
def all_paths(m, a):
    """set of (length, end, end) over all paths of the cycle with chord 0-a"""
    nb = [{(i+1)%m, (i-1)%m} for i in range(m)]; nb[0].add(a); nb[a].add(0); out = set()
    def go(p, S):
        if len(p) > 1: out.add((len(p)-1, p[0], p[-1]))
        for y in nb[p[-1]]:
            if y not in S: go(p+[y], S | {y})
    for i in range(m): go([i], {i})
    return out
def lemma_a():
    cases = bad = exc = noexc = 0
    for m in range(4, 13):
        for a in range(2, m-1):
            pairs = collections.defaultdict(set)
            for l, u, v in all_paths(m, a): pairs[l].add((u, v))
            for col in range(1, 2**m-1):
                f = [col >> i & 1 for i in range(m)]; parity = all(f[i] != f[(i+1)%m] for i in range(m))
                for l in range(1, m):
                    has = any(f[u] != f[v] for u, v in pairs[l]); e = m%2 == 0 and a%2 == 1 and parity and l%2 == 0
                    cases += 1; exc += e; bad += has == e; noexc += not has
    report('Lemma A, all m <= 12', bad == 0, f'{cases} cases, {exc} exceptional'); caught('Lemma A without the exception', noexc)
    # the relabelling used in Step 2: c_i -> c_{-i} gives chord position m-a, c_i -> c_{a-i} does not
    ok = all({0, -a % m} == {0, m-a} for m in range(4, 11) for a in range(2, m-1)); wrong = sum({(a-0)%m, 0} != {0, m-a} for m in range(4, 11) for a in range(2, m-1))
    report('symmetry c_i -> c_{-i}', ok); caught('symmetry c_i -> c_{a-i}', wrong)

# ---------- 2 Lemma B
def longest_chorded(n, adj):
    """longest cycle with a chord; adj = list of bit masks"""
    best = 0; end = [0]*(1 << n)
    for s in range(n): end[1 << s] = 1 << s
    for S in range(1, 1 << n):
        E = end[S]
        if not E: continue
        lo = (S & -S).bit_length()-1; c = bin(S).count('1')
        if c > best and c >= 4 and E & adj[lo] and sum(bin(adj[v] & S).count('1') for v in range(n) if S >> v & 1) > 2*c: best = c
        for v in range(n):
            if E >> v & 1:
                w = adj[v] & ~S & ~((2 << lo)-1)
                while w: b = w & -w; w ^= b; end[S | b] |= b
    return best
def lemma_b():
    rnd = random.Random(1); cnt = [0, 0]; bad = plus = cut = 0
    def one(n, edges):
        nonlocal bad, plus, cut
        adj = [0]*n
        for u, v in edges: adj[u] |= 1 << v; adj[v] |= 1 << u
        e = len(edges); q = (e-1)//(n-1); d = min(bin(x).count('1') for x in adj)
        if q < 2 and d < 3: return
        L = longest_chorded(n, adj)
        if e/(n-1) > 2:                                  # real q just below e/(n-1): length > 2q means length >= 2e/(n-1)
            cnt[0] += 1; bad += not L*(n-1) >= 2*e
            if q >= 2: bad += L < 2*q+1; plus += L < 2*q+2
        if d >= 3:
            if biconnected(graph_of(edges)): cnt[1] += 1; bad += L < min(n, 2*d)
            else: cut += L < min(n, 2*d)
    P = list(itertools.combinations(range(6), 2))
    for k in range(1 << 15):
        if k: one(6, [p for i, p in enumerate(P) if k >> i & 1])
    for n, r in ((7, 3000), (8, 1200)):
        P = list(itertools.combinations(range(n), 2))
        for _ in range(r): one(n, rnd.sample(P, rnd.randint(2*n-1, len(P))))
    one(7, [(i, j) for S in ((0, 1, 2, 3), (0, 4, 5, 6)) for i, j in itertools.combinations(S, 2)])
    report('Lemma B and Proposition 6, brute force', bad == 0, f'{cnt[0]} and {cnt[1]} graphs'); caught('Lemma B with length 2q+2', plus); caught('Proposition 6 without 2-connected', cut)
class Bad(Exception): pass
def need(c, msg=''):
    if not c: raise Bad(msg)
def short_path(adj, S, s, t):
    """shortest path from s to t with inner points in S"""
    pr = {s: None}; todo = deque([s])
    while todo:
        x = todo.popleft()
        if x == t:
            p = [t]
            while pr[p[-1]] is not None: p.append(pr[p[-1]])
            return p[::-1]
        for y in adj[x]:
            if y not in pr and (y in S or y == t) and not (x == s and y == t): pr[y] = x; todo.append(y)
def prop6(G, rnd, stat, greedy=True):
    """the proof of Proposition 6, literally"""
    def extend(P):
        S = set(P)
        while 1:
            for e in (0, -1):
                o = sorted(y for y in G[P[e]] if y not in S)
                if o: y = rnd.choice(o); S.add(y); P.insert(0, y) if e == 0 else P.append(y); break
            else: return P
    P = extend([rnd.choice(sorted(G))])
    while 1:
        w = len(P)-1; pos = {x: i for i, x in enumerate(P)}; A = {pos[y] for y in G[P[0]]}; B = {pos[y] for y in G[P[-1]]}
        c = [i for i in A if i-1 in B]
        if not c: break
        Z = P[:c[0]]+P[:c[0]-1:-1]
        if len(Z) == len(G): stat['a'] += 1; return Z
        S = set(Z); i, y = next((i, y) for i, z in enumerate(Z) for y in G[z] if y not in S); P = extend([y]+Z[i:]+Z[:i])
    pr = [(i-j, j, i) for j in B for i in A if j < i]
    if pr: _, j, i = min(pr); stat['b'] += 1; return P[:j+1]+P[:i-1:-1]
    al, be = max(A), min(B); E = {}
    for u in P:
        for v in G[u]:
            if v in pos and pos[v] > pos[u]+1: E[pos[u], pos[v]] = [u, v]
    rest = set(G)-set(P)
    while rest:
        comp = reach(G, min(rest), pos); rest -= comp; att = sorted({pos[y] for x in comp for y in G[x] if y in pos})
        for s, t in itertools.combinations(att, 2):
            if (s, t) not in E and t > s+1: E[s, t] = short_path(G, comp, P[s], P[t])
    l, r, Q = [None, 0], [None, al], [None, None]
    while r[-1] <= be:
        c = [(y, x) for x, y in E if x < r[-1] < y]; need(c, 'no ear'); y, x = max(c) if greedy else rnd.choice(sorted(c))
        l.append(x); r.append(y); Q.append(E[x, y])
    nu = len(r); need(r[nu-1] < w, 'end'); a1 = min(i for i in A if i > l[2]); b1 = max(i for i in B if i < r[nu-1])
    r[1] = a1; Q[1] = [P[0], P[a1]]; l.append(b1); r.append(w); Q.append([P[b1], P[w]])
    need(all(r[i] <= l[i+2] for i in range(1, nu-1)) and all(l[i+1] < r[i] for i in range(1, nu)), 'order')
    ed = [q[i:i+2] for q in [P[x:y+1] for x, y in [(0, l[2])]+[(r[i], l[i+2]) for i in range(1, nu-1)]+[(r[nu-1], w)]]+Q[1:] for i in range(len(q)-1)]
    H = graph_of(ed); need(len(ed) == len(H) and all(len(k) == 2 for k in H.values()) and len(reach(H, P[0])) == len(H), 'one cycle')
    need(G[P[0]] | G[P[-1]] <= set(H), 'neighbours'); stat['c'] += 1; Z = [P[0], min(H[P[0]])]
    while len(Z) < len(H): Z.append(next(y for y in H[Z[-1]] if y != Z[-2]))
    need(len(Z) >= 2*min(map(len, G.values()))+1, '2d+1'); return Z
def prop6_run():
    rnd = random.Random(2); full = lambda S: itertools.combinations(S, 2)
    def gens():
        for k in range(3, 6):
            for m in range(2, 6):
                yield graph_of(e for i in range(m) for e in full([0, 1]+list(range(2+i*k, 2+i*k+k))))
                yield graph_of([e for i in range(m+1) for e in full(range(i*(k+2), (i+1)*(k+2)))]+[e for i in range(m) for x in [i*(k+2)] for e in ((x+k+1, x+k+2), (x+k, x+k+3))])
            yield graph_of((i, k+j) for i in range(k) for j in range(3*k))
        for _ in range(400):
            w = rnd.randint(3, 5); n = rnd.randint(12, 40); G = {v: set() for v in range(n)}
            def add(u, v): G[u].add(v); G[v].add(u)
            for i in range(1, n):
                for j in rnd.sample(range(max(0, i-w-2), i), min(i, rnd.randint(2, w+1))): add(i, j)
            for v in range(n):
                c = [u for u in range(n) if u != v and abs(u-v) <= w+2 and u not in G[v]]
                if len(G[v]) < 3:
                    for u in rnd.sample(c, 3-len(G[v])): add(u, v)
            yield G
    fails = {True: 0, False: 0}; stat = {True: Counter(), False: Counter()}
    for G in gens():
        d = min(map(len, G.values()))
        if d < 3 or not biconnected(G): continue
        for g in (True, False):
            for _ in range(2):
                try:
                    Z = prop6(G, rnd, stat[g], g); c = len(Z); S = set(Z)
                    need(len(S) == c and all(Z[i] in G[Z[i-1]] for i in range(c)) and c >= min(len(G), 2*d) and sum(len(G[z] & S) for z in Z) > 2*c)
                except Bad: fails[g] += 1
    report('Proposition 6, construction', fails[True] == 0 and stat[True]['c'] > 100, f'cases {dict(stat[True])}'); caught('ears not chosen with largest right end', fails[False])

# ---------- Lemma A as a search over the path families of its proof; Lemma C
def fam_path(cyc, a, f, l):
    m = len(cyc); at = lambda I: [cyc[i % m] for i in I]
    for i in range(m):
        if f[i] != f[(i+l) % m]: return at(range(i, i+l+1))
    for i in range(l):
        k = l-1-i; L, R = list(range(-i, 1)), list(range(i, -1, -1))
        if i+k <= m-a-1 and f[-i] != f[(a+k) % m]: return at(L+list(range(a, a+k+1)))
        if i <= m-a-1 and k <= a-1 and f[-i] != f[a-k]: return at(L+list(range(a, a-k-1, -1)))
        if i <= a-1 and k <= m-a-1 and f[i] != f[(a+k) % m]: return at(R+list(range(a, a+k+1)))
        if i+k <= a-2 and f[i] != f[a-k]: return at(R+list(range(a, a-k-1, -1)))
def close(cyc, a, par, hang, n, exception=True, one_depth=False):
    """proof of Lemma C from a cycle with chord cyc[0]cyc[a]. par: parents in T_1; hang: parent of each point of F"""
    W = {}
    for v in cyc:
        L = [v]; q = hang[v]
        while q is not None: L.append(q); q = par[q]
        W[v] = L[::-1]
    dep = {v: len(W[v])-1 for v in cyc}; h = min(dep.values()); two = len(set(dep.values())) == 2 and not one_depth; info = 'b' if two else 'a'
    def lca(U):
        k = 0
        while len({W[v][k] for v in U}) == 1: k += 1
        return k-1
    z = lca(cyc); br = W[cyc[0]][z+1]; f = [W[v][z+1] == br for v in cyc]; l = 2*n-2*(h-z)-two
    if not 1 <= l <= len(cyc)-1: return None, 'length'
    p = fam_path(cyc, a, f, l)
    if p is None and exception and not two:
        info = 'exception'; red = [v for v, x in zip(cyc, f) if x]; z = lca(red); br = W[red[0]][z+1]
        f = [x and W[v][z+1] == br for v, x in zip(cyc, f)]; l = 2*n-2*(h-z)
        if 1 <= l <= len(cyc)-1: p = fam_path(cyc, a, f, l)
    if p is None: return None, info
    return p+W[p[-1]][z:-1][::-1]+W[p[0]][z+1:-1], info
def is_cycle(C, n, edge): return C is not None and len(C) == 2*n == len(set(C)) and all(edge(C[i-1], C[i]) for i in range(len(C)))
def lemma_c():
    rnd = random.Random(3); st = collections.Counter(); bad = fault = 0
    for _ in range(12000):
        n = rnd.randint(3, 8); two = rnd.random() < .4; h = rnd.randint(1, n-1-two); m = rnd.randint(2*n-1, 2*n+4); m += two and m % 2
        a = rnd.randint(2, m-2)
        if two or rnd.random() < .5:
            m += m % 2; a = min(a, m-2) | 1; a = a if a <= m-3 else m-3
        par = {('r',): None}; lev = [[('r',)]]
        for k in range(1, h+two):
            lev.append([])
            for i in range(rnd.randint(1, 4)): x = (k, i); par[x] = rnd.choice(lev[-2]); lev[-1].append(x)
        cyc = list(range(m)); hang = {}
        for v in cyc: hang[v] = rnd.choice(lev[h-1+(two and v % 2)])
        if not two and m % 2 == 0 and rnd.random() < .5 and h >= 2:       # force sides = branches
            par = {('r',): None}; lev = [[('r',)]]; cut = rnd.randint(1, h-1)
            for k in range(1, h):
                lev.append([(k, s, i) for s in (0, 1) for i in range(3)] if k >= cut else [(k, 0, 0)])
                for x in lev[-1]: par[x] = rnd.choice([y for y in lev[-2] if k <= cut or y[1] == x[1]])
            hang = {v: rnd.choice([y for y in lev[h-1] if len(y) < 3 or y[1] == v % 2]) for v in cyc}
        E = {frozenset((i, (i+1) % m)) for i in cyc} | {frozenset((0, a))} | {frozenset(x) for x in hang.items()} | {frozenset(x) for x in par.items() if x[1]}
        edge = lambda x, y: frozenset((x, y)) in E
        C, info = close(cyc, a, par, hang, n); st[info] += 1; bad += not is_cycle(C, n, edge)
        fault += not is_cycle(close(cyc, a, par, hang, n, False)[0], n, edge)
    report('Lemma C on random trees', bad == 0 and st['exception'] > 50, str(dict(st))); caught('Lemma C without the exceptional step', fault)

# ---------- 4 constants
def setup(eps, L):
    """all constants of Section 3 as functions of eps and L = log N"""
    c = {}; g = eps/(4*(1+eps)); c['p'] = g/16; c['eta'] = g/8; c['delta'] = eps/20; c['M'] = math.ceil(5*L); c['K_1'] = math.log(64)
    c['b_0'] = math.ceil(2/c['eta']*math.log(64/c['eta']**2)); c['K'] = math.log(256*c['b_0']); c['kappa'] = c['K']/c['p']; c['gap'] = 2*L/c['p']
    c['thr'] = c['M']*c['kappa']+c['b_0']*c['gap']; c['J'] = c['b_0']+1+2*math.ceil(1/c['delta'])+1; c['theta'] = 3*c['J']*L/c['delta']; return g, c
def constants(C0=1e11, change=lambda c: None):
    fails = Counter(); least = {}
    for i in range(0, 33):
        eps = 10**(-i/4); C = C0/eps**5; L = 1.
        for _ in range(200): L = max(math.log(2), math.log(2*C*L))       # n < N/2 and n >= C log N: least possible log N
        for y in range(0, 40):
            Lam = L*10**(y/3); n = C*Lam; g, c = setup(eps, Lam); change(c)
            p, eta, dl, M, K1, b0, K, thr, J, th = (c[k] for k in ('p', 'eta', 'delta', 'M', 'K_1', 'b_0', 'K', 'thr', 'J', 'theta')); eK = math.exp(-K); N1 = math.exp(-Lam); ps = 2*p/M
            q = {'K1': min(p, dl)*n/(9*Lam), 'K2': eta**2*n/(32*thr), 'K3': eta*n/(M/2+1), 'K4': p*eta*n/(5120*K1**2*M), 'K5': p*eta**2*n/(32*K1*M), 'K6': eps*n/(100*th), 'K7': n/(M*b0/2+J),
                 'K9': (b0-1)*math.log1p(eta)/math.log(8*b0/eta), 'K10': 1/32/(8*b0*eK)*(1+1e-9),
                 'M': 6*Lam/M, 'b_0': 1600/eps**2/b0, 'K': 13/eps**2/K, 'J': 1650/eps**2/J, 'thr': 420000*Lam/eps**3/thr, 'theta': 99000*Lam/eps**3/th, 'successes': M/2/(Lam/math.log(1.5)), 'log N > 25': Lam/25,
                 'GROW': .125/(4*b0*eK+2*ps), 'hub': .125/(b0*eK+2*ps), 'b1': .125/(4*math.exp(-K1)+8*b0*eK+2*ps), 'b2': .125/(320*K1**2*M/(p*eta*n)+4*b0*eK),
                 'fail col': 1/(N1**2+M*N1**3+.25), 'fail Res': 1/(N1+.5), 'fail Z': 1/((J+1)*N1**2+1e-300), 'shrink': math.log(1/(16*p))/4*n/(3*Lam)}
            q['8.6'] = ((1-6*dl)*(1+.75*eps)-4*eps/100-1)/(.18*eps)
            if max(abs((1+eps)*(1-g)-1-.75*eps), abs(8*p+4*eta-g)) > 1e-12: fails['K8'] += 1
            for k, v in q.items():
                fails[k] += v < 1
                if k in ('K1', 'K2', 'K3', 'K4', 'K5', 'K6', 'K7'): least[k] = min(least.get(k, 1e99), v)
    return +fails, least
def ramsey_constant(C0):
    bad = 0; worst = 0
    for i in range(0, 25):
        eps = 10**(-i/4); C2 = 1e11/(eps/4)**5; C1 = C0/eps**6
        for lk in [math.log(2)*1.4**i for i in range(60)]:
            for u in (1, 10, 1e6, 1e30): n = C1*lk*u; r = C2*(math.log(3)+lk+math.log(n))/n; worst = max(worst, r); bad += r > 1 or 3*C2*max(math.log(3), lk, math.log(n)) > n
    return bad, worst
def constant_checks():
    f, least = constants(); report('constants (K1)-(K10), 3.1, budgets, 8.6', not f, f'33 values of eps, 40 of N each; slack factors '+' '.join(f'{k}:{v:.3g}' for k, v in least.items())+f' {dict(f)}')
    f, _ = constants(1e10); caught('C = 10^10/eps^5', sum(f.values()), str(sorted(f)))
    f, _ = constants(change=lambda c: c.update(b_0=c['b_0']//2)); caught('b_0 halved', f['K9'])
    f, _ = constants(change=lambda c: c.update(K=c['K']-1)); caught('K smaller by 1', f['K10'])
    bad, w = ramsey_constant(2e16); report('constant of Corollary 2', bad == 0, f'largest C(eps/4) log(3kn) / n is {w:.3f}'); caught("C' = 10^15/eps^6", ramsey_constant(1e15)[0])

# ---------- 5 tools
def tools():
    bad = weak = 0
    for tau in (5, 20, 60, 200):
        for y in (.001, .004, 1/128, .0625, .2, .5):
            pm = [math.comb(tau, i)*y**i*(1-y)**(tau-i) for i in range(tau+1)]; tail = lambda z: sum(pm[max(0, math.ceil(z-1e-12)):])
            bad += tail(2*tau*y) > math.exp(-tau*y/3)*(1+1e-9); bad += tail(tau/4) > (16*y)**(tau/4)*(1+1e-9); weak += tail(tau/4) > (2*y)**(tau/4)*(1+1e-9)
    report('Chernoff and (4.1) on binomials', bad == 0); caught('(4.1) with 2y in place of 16y', weak)
    con = sum(1-(1-ps)**i < ps*i/(2*k1)/(1-ps)*(1-1e-9) for k1 in (math.log(64),) for ps in (1/16, .01, 1e-4) for i in range(1, int(k1/ps)+1, max(1, int(k1/ps)//500)))
    pop = lambda f: sum(math.log(j) > math.log(f/e)+(j-1)*math.log1p(e)+1e-12 for e in [10**(-x/3) for x in range(5, 13)] for j in range(1, 3000))
    report('inequalities of 7.4', pop(1) == 0 and con == 0); caught('one label with 1/4 of the growth', pop(1/4))
    rnd = random.Random(5); bad = low = 0
    for _ in range(60):                                                  # (4.2): variance of the number of outer points with a marked neighbour
        n = 9; y = rnd.choice([.05, .2, .4]); nb = [rnd.sample(range(6), rnd.randint(1, 3)) for _ in range(3)]
        val = [sum(not S >> 6+i & 1 and any(S >> w & 1 for w in nb[i]) for i in range(3)) for S in range(1 << n)]; pr = [y**S.bit_count()*(1-y)**(n-S.bit_count()) for S in range(1 << n)]
        m = sum(a*b for a, b in zip(val, pr)); var = sum(a*a*b for a, b in zip(val, pr))-m*m; g = [sum(w in q for q in nb) for w in range(6)]+[1]*3
        bad += var > y*sum(x*x for x in g)+1e-12; low += var > y*sum(g)/2
    report('(4.2), variance by enumeration', bad == 0, '60 cases'); caught('(4.2) with half the sum of g_i in place of the squares', low)
def chain_lemma():
    """all markings of up to 9 points: both parts, and the independence used in the proof"""
    g = random.Random(11); T = 1e-10; pts = bad = inc = incsum = 0; tight = 0.
    for it in range(400):
        n = g.randint(5, 9); r = g.randint(2, 5); lay = sorted(list(range(1, r+1))+[g.randint(1, r) for _ in range(n-r)]); n = len(lay); y = g.uniform(.15, .75); q = [g.uniform(.15, .75) if it % 2 else y for _ in range(n)]
        w = [1.]
        for i in range(n): w = [x*(1-q[i]) for x in w]+[x*q[i] for x in w]
        P = lambda f: sum(w[S] for S in range(1 << n) if f(S)); Al = []; good = []; dens = g.uniform(.4, 1)     # good[v]: list of bool over all markings S
        for v in range(n):
            c = [u for u in range(n) if lay[u] < lay[v]]; Al.append([u for u in c if g.random() < dens] or c[:1])
            good.append([lay[v] == 1 or any(S >> u & 1 and good[u][S] for u in Al[v]) for S in range(1 << n)])
        xi = max(math.prod(1-q[u] for u in Al[v]) for v in range(n) if lay[v] > 1); beta = [P(lambda S: not good[v][S]) for v in range(n)]; pts += n
        bad += sum(beta[v] > (lay[v]-1)*xi+T for v in range(n)); tight = max([tight]+[beta[v]/((lay[v]-1)*xi) for v in range(n) if lay[v] > 1])
        for U in [Al[v] for v in range(n) if lay[v] > 1]+[[u for u in range(n) if g.random() < .5] for _ in range(3)]:
            if not U: continue
            hit = 1-math.prod(1-q[u] for u in U); lost = P(lambda S: any(S >> u & 1 for u in U) and not any(S >> u & 1 and good[u][S] for u in U)); bad += lost > (r-1)*xi*hit+T or lost > max(beta[u] for u in U)*hit+T
            for sign in (-1, 1):                                          # decreasing order: "first(U) = u" and "u is bad" are independent; increasing: not
                before = 0; a = b = 0
                for u in sorted(U, key=lambda u: (sign*lay[u], u)):
                    f = lambda S: S >> u & 1 and not S & before
                    x = P(lambda S: f(S) and not good[u][S]); z = P(f)*beta[u]; a += x; b += z; before |= 1 << u
                    if sign < 0: bad += abs(x-z) > T
                    else: inc += abs(x-z) > T
                if sign > 0: incsum += a > b+T
    report('Chain Lemma, all markings', bad == 0, f'{pts} points in 400 cases, largest quotient of the two sides of (i) {tight:.3f}'); caught('increasing instead of decreasing layers: independence', inc); caught('increasing layers: last step of (4.4)', incsum)

# ---------- 6 Section 8 on small graphs
def peel(A, b, th):
    """8.2; A: adjacency sets of H_1; returns the point set of H_2"""
    U = set(A)
    while 1:
        cnt = {v: Counter(b[u] for u in A[v] & U) for v in U}
        out = {v for v in U if sum(b[u] == b[v]+1 or cnt[u][b[v]] >= th for u in A[v] & U) < th}
        if not out: return U
        U -= out                                                         # deleting all violators at once gives the same final set
def sets_Q(NB, b, th, J):
    Q = [set()]
    for i in range(1, J+1): Q.append({v for v in NB if b[v] == i or len(NB[v] & Q[-1]) >= th})
    return Q
def stop_index(NB, Q, R0, J, dl):
    vol = [sum(len(NB[v]) for v in q) for q in Q]; tot = sum(map(len, NB.values()))
    return next((t for t in range(R0+1, J-1, 2) if vol[t+2]-vol[t] <= dl*tot), None)
def section8_small():
    g = random.Random(4); bad = nop = peeled = bdn = wrong = 0
    for _ in range(1500):
        N = g.randint(8, 34); R0 = g.randint(1, 6); b = [g.randint(1, R0) for _ in range(N)]; q = .3+.7*g.random()**2; th = g.choice([1, 2, 2.5, 3, 4]); dl = g.choice([.5, .3, .15]); J = R0+2*math.ceil(1/dl)+1
        A = {v: set() for v in range(N)}
        for u, v in itertools.combinations(range(N), 2):
            if abs(b[u]-b[v]) <= 1 and g.random() < q: A[u].add(v); A[v].add(u)
        def test(H):
            nonlocal bdn, wrong
            NB = {v: A[v] & H for v in H}; Q = sets_Q(NB, b, th, J); no = any(not Q[i] <= Q[i+2] for i in range(1, J-1)) or any(Q[i] | Q[i+1] != H for i in range(R0, J))
            t = stop_index(NB, Q, R0, J, dl)
            if t is None: return True
            X, Y = Q[t], Q[t+1]; X0, Y0, P = X-Y, Y-X, X & Y; Bd = Y0 & Q[t+2]; Yp = Y0-Bd; e = sum(map(len, NB.values()))/2; bdn += bool(Bd)
            use = sum(len(NB[v] & P) for v in P)/2+sum(len(NB[v] & Yp) for v in X0)
            return no or any(len(NB[v] & X) >= th for v in X0) or any(len(NB[v] & Y) >= th for v in Yp) or sum(len(NB[v]) for v in Bd) > 2*dl*e or use < e-2*dl*e-th*(len(X0)+len(Y0))
        H = peel(A, b, th); lost = (sum(map(len, A.values()))-sum(len(A[v] & H) for v in H))/2; bad += lost > 3*th*N; peeled += len(H) < N
        if H: bad += test(H)
        nop += test(set(A))
    report('Section 8 on small graphs: Claims III and IV, stopping index, edge count', bad == 0 and peeled > 50 and bdn > 0, f'1500 graphs, {peeled} with peeling, {bdn} with nonempty boundary'); caught('no peeling', nop)

# ---------- 7 the whole construction
def verify(edges, cyc, length):
    """separate verifier: knows the edge list, the wanted length and the closed cycle, nothing else"""
    if len(cyc) != length: return 'length'
    if len(set(cyc)) != len(cyc): return 'repeated point'
    steps = {(cyc[i-1], cyc[i]) for i in range(len(cyc))}; there = (steps | {(v, u) for u, v in steps}).intersection(edges)
    return 'ok' if all((u, v) in there or (v, u) in there for u, v in steps) else 'missing edge'
class Stop(Exception): pass                                              # toy constants do not suffice; no claim of the paper is violated
class Broken(Exception): pass                                            # an invariant of the paper is violated
def inv(c, msg):
    if not c: raise Broken(msg)
def core(adj, pts, d):
    """largest subgraph with minimum degree >= d"""
    S = set(pts); deg = {v: len(adj[v] & S) for v in S}; todo = [v for v in S if deg[v] < d]
    while todo:
        v = todo.pop()
        if v in S:
            S.discard(v)
            for u in adj[v] & S:
                deg[u] -= 1
                if deg[u] < d: todo.append(u)
    return S
def run(adj, n, rng, q, fault, cnt):
    G1 = core(adj, adj, q['mind'])
    if not G1: raise Stop('no dense part')
    nb = {v: adj[v] & G1 for v in G1}; M, b0, eta, p = q['M'], q['b0'], q['eta'], q['p']
    x = q['x'] if q['x'] in G1 else rng.choice(sorted(G1)); col = {v: rng.randint(1, M) if rng.random() < p else 0 for v in sorted(G1)}
    Fr = {x}; pi = {}; lab = {x: 0}; A1 = set(nb[x]); D = 0; last = None
    for v in A1: pi[v] = x; lab[v] = 1
    for s in range(1, M+1):                                              # attempt s (7.3)
        U = G1-Fr; inv(all(v in U and pi[v] in Fr and lab.get(pi[v]) == D and lab[v] == D+1 and pi[v] in nb[v] for v in A1), 'state before an attempt')
        if not A1: raise Stop('start set used up')
        lay = [set(A1)]; B = set(A1); c = Counter(u for w in A1 for u in nb[w])
        while 1:
            b = len(lay); new = {u for u in c if u in U and u not in B and c[u] >= q['Mkap']+b*q['gap']}
            if len(B)+len(new) <= (1+eta)*len(B):
                O = {u for u in c if u in U and u not in B and u not in new}; low = sum(c[u] for u in O); typ = 'FEW' if low <= eta*n*len(B) else 'MANY'; break
            if b == b0: typ = 'GROW'; O = new; break                     # the layers are cut at b_0; the new points A_{b_0+1} are the candidates
            lay.append(new); B |= new
            for w in new:
                for u in nb[w]: c[u] += 1
        cnt[typ] += 1
        if typ == 'FEW': last = lay+[new]; break
        W = {v for v in G1 if col[v] == s}; good = set(lay[0]); tp = {}; tl = {v: lab[v] for v in lay[0]}; below = set(lay[0])
        for A in lay[1:]:                                                # parents and labels of this attempt, kept only if it succeeds
            for v in sorted(A):
                w = min((w for w in nb[v] & below if w in W and w in good), default=None)
                if w is not None: tp[v] = w; tl[v] = tl[w]+1; good.add(v)
            below |= A
        cnt['bad points'] += len(B-good); inv(all(D+1 <= tl[v] <= D+i+1 for i, A in enumerate(lay) for v in A & good), '(7.5)')
        hub = next((w for w in sorted(B) if len(nb[w] & O) >= 4*len(B)), None) if typ == 'MANY' else None; ch = {}
        if hub is not None: ch = {v: hub for v in nb[hub] & O-W} if hub in good else {}
        else:
            pool = B if fault == 'bad parent' else good
            for v in O-W:
                w = min(nb[v] & pool & W, default=None)
                if w is not None: ch[v] = w
        lb = lambda w: tl.get(w, lab.get(w, 0)); cl = Counter(lb(w) for w in ch.values()); new_D = min(cl, key=lambda l: (-cl[l], l)) if cl else 0
        A2 = {v for v in ch if lb(ch[v]) == new_D or fault == 'all labels'}; Fr |= W; cnt['labels'] += len(cl) > 1
        if len(A2) >= q['fac']*len(A1) and rng.random() >= q['force']:   # success; "force" makes attempts fail artificially
            cnt['success '+typ] += 1; cnt['hub'] += hub is not None; pi.update(tp); lab.update(tl); D0 = D; D = D if fault == 'depth' else new_D; inv(fault or D0 < D <= D0+b0, 'depth of a stage')
            for v in A2: pi[v] = ch[v]; lab[v] = new_D+1
            if hub is not None: Fr.add(hub)
            A1 = A2
        else: cnt['failure '+typ] += 1; A1 = A1 if fault == 'no shrinking' else A1-W
    if last is None: raise Stop('colours used up')
    # 7.6 Res
    BB = set().union(*last)
    for tries in range(60 if q['strict'] else 1):
        Res = {v for v in sorted(G1) if rng.random() < q['pres']}; good = set(last[0]); np = {}; b = {v: 1 for v in last[0]}
        for i, A in enumerate(last[1:], 2):
            for v in A:
                w = min(((nb[v] & last[i-2] if fault != 'any layer' else {u for u in nb[v] if b.get(u, i) < i}) & Res & good), default=None)
                if w is not None: np[v] = w; b[v] = i; good.add(v)
        if good == BB: cnt['Res without a miss'] += 1; break
    else:
        if q['strict']: raise Stop('Res')
    for v in np: pi[v] = np[v]; lab[v] = D+b[v]
    H = good-Res if fault != 'keep Res' else good; H1 = {v: {u for u in nb[v] & H if abs(b[u]-b[v]) <= 1 or fault == 'long edges'} for v in H}
    # (S2)-(S4), judged from H, pi, b, D alone
    dep = {}
    for v in H:
        w = pi[v]; path = [v]
        while w != x: inv(w in pi and w in nb[path[-1]] and len(path) <= len(G1), 'tree edge'); path.append(w); w = pi[w]
        inv(x in nb[path[-1]] and len(path) == D+b[v], 'S3'); dep[x] = 0
        for i, w in enumerate(path[1:][::-1]): dep[w] = i+1
    inv(not H & set(dep), 'S2'); inv(all(abs(b[u]-b[v]) <= 1 for v in H for u in H1[v]), 'S4'); par = {w: pi[w] if w != x else None for w in dep}
    # Section 8
    S = core(H1, H, q['mind2']); H1 = {v: H1[v] & S for v in S}; th = q['theta']; H2 = peel(H1, b, th)
    if not H2: raise Stop('F too thin')
    NB = {v: H1[v] & H2 for v in H2}; R0 = b0+1; J = R0+2*math.ceil(1/q['delta'])+1; Q = sets_Q(NB, b, th, J); t = stop_index(NB, Q, R0, J, q['delta']); inv(t is not None, 'stopping index'); X, Y = Q[t], Q[t+1]; inv(X | Y == H2, 'X and Y')
    X0, Y0 = X-Y, Y-X; Bd = Y0 & Q[t+2]
    for tries in range(60 if q['strict'] else 1):
        Z = {v: rng.randint(1, J) if rng.random() < q['pz'] else 0 for v in sorted(S)}; ok = [set()]; up = {}
        for i in range(1, J+1):
            ok.append(set())
            for v in Q[i]:
                w = pi[v] if b[v] == i else min((u for u in NB[v] & ok[i-1] if Z[u] == i-1), default=None)
                if w is not None: ok[i].add(v); up[v, i] = w
        if ok == Q: cnt['Z without a miss'] += 1; break
    else:
        if q['strict']: raise Stop('Z')
    for i in range(1, J+1):
        for v in ok[i]:
            if Z[v] == i: par[v] = up[v, i]; dep[v] = dep[par[v]]+1; inv(dep[v] == D+i, 'T_1')
    un = lambda S, i: {v for v in S if v in ok[i] and (Z[v] == 0 or fault == 'keep coloured')}
    P1, X1, Y1 = un(X & Y, t), un(X0, t), un(Y0-Bd, t+1); e1 = sum(len(NB[v] & P1) for v in P1)/2; e2 = sum(len(NB[v] & Y1) for v in X1); two = e2*max(1, len(P1)) > e1*max(1, len(X1)+len(Y1))
    F = {v: NB[v] & (P1 if not two else Y1 if v in X1 else X1) for v in (X1 | Y1 if two else P1)}
    if max(e1/max(1, len(P1)), e2/max(1, len(X1)+len(Y1))) <= n: raise Stop('F too thin')
    if D+t+1 > n-1: raise Stop('depth too large')
    hang = {v: up[v, t+(v in Y1)] for v in F}; inv(not set(F) & set(par), 'F meets T_1'); inv(all(dep[hang[v]] == D+t-1+(v in Y1) for v in F), 'hanging depth'); cnt['case b' if two else 'case a'] += 1; cnt['D max'] = max(cnt['D max'], D)
    # a cycle with a chord on at least 2n-1 points: rotations of a path in the subgraph of minimum degree >= n
    K = core(F, F, n); F = {v: F[v] & K for v in K}
    for _ in range(300):
        path = [rng.choice(sorted(K))]; on = set(path)
        for _ in range(8*len(K)):
            free = sorted(F[path[-1]]-on)
            if free: path.append(rng.choice(free)); on.add(path[-1])
            else: i = path.index(rng.choice(sorted(F[path[-1]]))); path[i+1:] = path[i+1:][::-1]
            k = next((k for k in range(len(path)-2*n+1, max(-1, len(path)-4*n), -1) if path[k] in F[path[-1]]), None)
            if k is not None:
                cyc = path[k:]; m = len(cyc); at = {v: i for i, v in enumerate(cyc)}; chords = [(at[u], at[v]) for u in cyc for v in F[u] if v in at and (at[u]-at[v]) % m not in (0, 1, m-1)]
                if chords:
                    i, j = rng.choice(sorted(chords)); C, info = close(cyc[i:]+cyc[:i], (j-i) % m, par, hang, n, True, fault == 'one depth'); inv(C is not None, 'Lemma C'); return C
    raise Stop('no long cycle found by the search')
def make_graph(kind, rng):
    E = set(); x = None
    def join(A, B, d):
        for v in B:
            for u in rng.sample(A, min(d, len(A))):
                if u != v: E.add((min(u, v), max(u, v)))
    dense = lambda A, d: join(A, A, d//2)
    if kind == 'random': dense(range(2500), 130)
    elif kind == '12 big points': join(range(12), range(12, 2500), 12); dense(range(12, 2500), 110)
    elif kind == 'one hub': dense(range(2500), 120); join([0], range(1, 2500), 1)
    elif kind in ('growing layers', 'blob tree'):
        s = 90; o = 0; prev = None
        while o < 3500:
            A = range(o, o+int(s)); o += int(s)
            if not prev: dense(A, 70)
            elif kind == 'growing layers': join(prev, A, min(60, len(prev)))
            else:
                blobs = [prev[i:i+45] for i in range(0, len(prev), 45)]
                for i in range(0, len(A), 45): join(rng.choice(blobs), A[i:i+45], 45)
            prev = A; s *= 1.35
        dense(prev, 110); x = 0
    elif kind == 'bipartite': join(range(1200), range(1200, 2500), 110)
    elif kind == 'pieces':
        o = 0
        for m in (120, 400, 1500): dense(range(o, o+m), 110); o += m
        join(range(120), range(120, 520), 25); join(range(120, 520), range(520, o), 25)
    elif kind == 'strict: complete bipartite': join(range(300), range(300, 750), 300); x = 0
    elif kind == 'strict: growing cliques':
        o = 0; prev = None
        for m in (110, 180, 300, 450):
            A = range(o, o+m); dense(A, 2*m); o += m
            if prev: join(prev, A, 90)
            prev = A
        x = o; join([x], range(110), 1)
    elif kind == 'strict: dense random': dense(range(600), 700); x = 0
    return sorted(E), x
TOY = dict(M=14, b0=2, eta=.2, p=.6, Mkap=14, gap=2, pres=.2, force=.3, mind=20, mind2=16, theta=4, delta=.34, pz=.4, fac=1.3, strict=False, x=None)
STRICT = dict(M=8, b0=2, eta=.2, p=.5, Mkap=20, gap=55, pres=.2, force=.3, mind=20, mind2=16, theta=62, delta=.5, pz=.7, fac=1.3, strict=True, x=None)
KINDS = ['random', '12 big points', 'one hub', 'growing layers', 'blob tree', 'pieces', 'bipartite', 'strict: complete bipartite', 'strict: growing cliques', 'strict: dense random']
FAULTY = {('random', 1), ('12 big points', 0), ('pieces', 1), ('pieces', 2), ('bipartite', 1), ('growing layers', 1)}               # runs repeated with every planted fault
def whole():
    tot = Counter(); out = Counter(); broken = 0; tamper = 0; cycles = 0; per = {}; F = Counter(); runs = Counter()
    faults = {'no shrinking': 'start set keeps its coloured points after a failed attempt', 'depth': 'base depth not updated after a success', 'bad parent': 'new start set hung at points that miss the root', 'all labels': 'start set with several labels', 'any layer': 'last stage: parent in any earlier layer',
              'keep Res': 'points of Res kept in H', 'long edges': 'edges between distant layers kept', 'keep coloured': 'coloured points kept in F', 'one depth': 'both sides of F treated as if at one depth'}
    for kind in KINDS:
        cnt = Counter(); res = Counter(); strict = kind.startswith('strict')
        for seed in range(5 if not strict else 4):
            E, x = make_graph(kind, random.Random(100*seed+KINDS.index(kind))); adj = graph_of(E); n = 13; q = dict(STRICT if strict else TOY, x=x)
            if seed % 4 == 3 and not strict: q.update(b0=3); n = 15
            for f in ['']+(list(faults) if (kind, seed) in FAULTY else []):
                rng = random.Random(seed); c2 = cnt if not f else Counter()
                try: C = run(adj, n, rng, q, f, c2); r = verify(E, C, 2*n)
                except Stop as e: C = None; r = 'stop: '+str(e)
                except Broken as e: C = None; r = 'BROKEN: '+str(e)
                if f: runs[f] += 1; F[f] += r != 'ok' and not r.startswith('stop'); continue
                res[r] += 1; broken += r != 'ok' and not r.startswith('stop')
                if r == 'ok':
                    cycles += 1; tamper += verify(E, C[:-1], 2*n) != 'ok'; d = C[:]; d[3] = d[7]; tamper += verify(E, d, 2*n) != 'ok'; tamper += verify([e for e in E if set(e) != {C[0], C[1]}], C, 2*n) != 'ok'
        tot.update({k: v for k, v in cnt.items() if k != 'D max'}); per[kind] = res; print('        ', kind, '|', dict(res), '|', ', '.join(f'{k} {v}' for k, v in sorted(cnt.items()) if v), flush=True)
    seen = ('success GROW', 'success MANY', 'failure GROW', 'failure MANY', 'hub', 'labels', 'case a', 'case b', 'Res without a miss', 'Z without a miss', 'bad points')
    report('whole construction', broken == 0 and cycles >= 30 and all(tot[k] for k in seen) and all(per[k]['ok'] for k in KINDS if k != 'blob tree'), f'{cycles} cycles of length exactly 2n verified, {sum(v for r in per.values() for k, v in r.items() if k != "ok")} runs stopped because toy constants were too weak, no invariant violated')
    report('tampered cycles are rejected', tamper == 3*cycles, f'{tamper} of {3*cycles}')
    for f, t in faults.items(): caught(t, F[f], f'in {runs[f]} runs')

# ---------- 8 lower bounds
def lower():
    def colouring(k, n, swap):
        pt = [(i, s, y) for i in range(1, k) for s in (0, 1) for y in range(n-1)]; G = {c: {} for c in range(1, k+1)}
        for u, v in itertools.combinations(range(len(pt)), 2):
            i, s, _ = pt[u]; j, r, _ = pt[v]; c = k if i == j else (i if s == r or swap else j); G[c].setdefault(u, set()).add(v); G[c].setdefault(v, set()).add(u)
        return G
    def has(G, L):                                                    # is there a cycle of length L
        def go(s, v, S, k):
            if k == L: return s in G[v]
            return any(go(s, w, S | {w}, k+1) for w in G[v] if w > s and w not in S)
        return any(go(s, s, {s}, 1) for s in G)
    good = bad = 0
    for k, n in ((2, 2), (2, 3), (3, 2), (4, 2), (5, 2), (3, 3), (4, 3), (2, 4), (3, 4)):
        good += any(has(G, 2*n) for G in colouring(k, n, False).values()); bad += any(has(G, 2*n) for G in colouring(k, n, True).values())
    report('colouring of Proposition 3', good == 0, '9 pairs (k,n)'); caught('wrong colour between blocks', bad)

def short_cycles():
    """Proposition 11: number of 2n-cycles through an edge, number sharing an edge with a given one, and the condition of the local lemma in exact arithmetic"""
    from fractions import Fraction as Fr
    bad = wrong = cases = few = 0
    for n in (2, 3):
        for N in range(2*n, 9 if n == 2 else 8):
            cyc = [frozenset(frozenset((c[i-1], c[i])) for i in range(2*n)) for S in itertools.combinations(range(N), 2*n) for p in itertools.permutations(S[1:]) if p[0] < p[-1] for c in [(S[0],)+p]]
            bad += len(set(cyc)) != len(cyc); form = math.prod(range(N-2*n+1, N-1)); bad += sum(frozenset((0, 1)) in c for c in cyc) != form
            share = sum(bool(c & cyc[0]) for c in cyc); bad += share > 2*n*form; wrong += share > form
    e = Fr(2718281828459045236, 10**18)                                    # slightly more than e
    for c in (Fr(1), Fr(3, 2), Fr(2), Fr(5, 2), Fr(7)):
        for n in range(2, 9):
            k0 = math.ceil(2*e*n*(c*n)**(2*n-2))
            for k in (k0, k0+1, 2*k0, 10*k0+3):
                N = math.floor(c*k*n)+1; cases += 1; cnt = 2*n*math.prod(range(N-2*n+1, N-1)); bad += not (N > c*k*n and N-1 <= c*k*n and cnt <= 2*n*(c*k*n)**(2*n-2) and e*cnt <= k**(2*n-1))
            few += e*2*n*(c*k0*n)**(2*n-2) > Fr(k0)**(2*n-2)
    report('Proposition 11, counting and condition', bad == 0, f'{cases} triples (c,n,k)'); caught('only the cycles through one edge counted', wrong); caught('probability k^-(2n-2) instead of k^-(2n-1)', few)


lemma_a(); lemma_b(); prop6_run(); lemma_c(); constant_checks(); tools(); chain_lemma(); section8_small(); whole(); lower(); short_cycles()
print('ALL OK' if all(results) else 'SOMETHING FAILED', f'{len(results)} lines, {time.time()-T0:.0f} s'); sys.exit(not all(results))
