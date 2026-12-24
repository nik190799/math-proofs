"""Checks the computer part of b10.md: n(2,10) = 42.   python3 check10.py   (last line: ALL CHECKS PASSED)

Python 3 only, exact integer arithmetic only.  A certificate in certs10/ holds weights (inputs for Lemma 2 and Lemma 4(a)) and
multipliers.  It makes no claims: the program itself decides what the weights exclude, and whatever they do not exclude counts
as possible.  Certificate weights are integers in units of 1/1024, so products of two weights are in units of 1/2^20;
exact.up(e) is an integer >= 2^96 * 2^(e/2^20)."""
import sys, os, json, glob, time
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from exact import up, ONE, small

HERE = os.path.dirname(os.path.abspath(__file__))
UNIT = 1024


class Pair:
    """Everything known about a normalised jam with M edges and N members of size b."""

    def __init__(self, cert, smaller):
        self.b, self.M, self.N = b, M, N = cert["b"], cert["M"], cert["N"]
        self.smaller = smaller                      # smaller[b', N'] = M0: no jam has <= M0 edges, <= N' members, sizes >= b'
        self.weights = {}                           # sorted tuple of types -> list of (a, z_1, ..., z_q)
        for types, ws in cert["weights"]:
            self.weights[tuple(map(tuple, types))] = [tuple(w) for w in ws]
        self.cs = {(D, r): c for D, r, c in cert["residual"]}
        self.types = [(D, r) for D in range(1, M + 1) for r in range(1, N) if self.type_ok((D, r))]
        self.xs = {}                                # possible x for an edge between two types
        for s, t in combinations_with_replacement(self.types, 2):
            self.xs[s, t] = self.xs[t, s] = [x for x in range(max(0, s[1] + t[1] - N), min(s[1], t[1]) + 1)
                                              if self.pair_ok(s, t, x)]
        self.tri_memo, self.k4_memo, self.join_memo, self.res_memo = {}, {}, {}, {}

    # ---- Lemma 2 -------------------------------------------------------------------------------------------------------
    @lru_cache(None)
    def powers(self, types, w):
        """Upper bounds for 2^(E_P), P a subset of the clique given as a bit mask."""
        a, z = w[0], w[1:]
        assert a >= 0 and len(z) == len(types) and all(a + s >= 0 for s in z)
        e = a * a * self.M - 2 * UNIT * a * self.b + a * sum(t[0] * s for t, s in zip(types, z))
        e += sum(s * t for s, t in combinations(z, 2))
        return [up(e - 2 * UNIT * sum(s for i, s in enumerate(z) if P >> i & 1)) for P in range(1 << len(z))]

    def allowed(self, types, n):
        """False if the numbers n[P] violate Lemma 2 for one of the stored weights."""
        return all(sum(c * p for c, p in zip(n, self.powers(types, w))) >= ONE for w in self.weights.get(types, ()))

    def type_ok(self, t):
        return self.allowed((t,), (self.N - t[1], t[1]))

    def pair_ok(self, s, t, x):
        if s > t: s, t = t, s
        return self.allowed((s, t), (self.N - s[1] - t[1] + x, s[1] - x, t[1] - x, x))

    def triangle_ok(self, t, x):
        """Three pairwise adjacent colours of types t[0..2]; x = (x01, x02, x12)."""
        key = (t, x)
        if key not in self.tri_memo:
            self.tri_memo[key] = self.triangle_test(*sort_clique(t, x))
        return self.tri_memo[key]

    def triangle_test(self, t, x):
        if min(D for D, r in t) < 2: return False
        (x01, x02, x12), (r0, r1, r2) = x, [r for D, r in t]
        for z in range(min(x) + 1):                 # z = number of members containing all three
            n = (self.N - r0 - r1 - r2 + x01 + x02 + x12 - z, r0 - x01 - x02 + z, r1 - x01 - x12 + z, x01 - z,
                 r2 - x02 - x12 + z, x02 - z, x12 - z, z)
            if min(n) >= 0 and self.allowed(t, n): return True
        return False

    def k4_ok(self, t, x):
        """Four pairwise adjacent colours; x = (x01, x02, x03, x12, x13, x23)."""
        key = (t, x)
        if key not in self.k4_memo:
            self.k4_memo[key] = self.k4_test(*sort_clique(t, x))
        return self.k4_memo[key]

    def k4_test(self, t, x):
        if min(D for D, r in t) < 3: return False
        return any(self.allowed(t, n) for n in k4_patterns([r for D, r in t], x, self.N))

    # ---- Lemma 4 -------------------------------------------------------------------------------------------------------
    def residual_ok(self, t, Mp, rho):
        """May a colour of type t leave a residual jam with exactly Mp edges and removed incidences rho?"""
        key = (t, Mp, rho)
        if key not in self.res_memo:
            self.res_memo[key] = self.residual_test(t, Mp, rho)
        return self.res_memo[key]

    def residual_test(self, t, Mp, rho):
        (D, r), b, n = t, self.b, self.N - t[1]
        if Mp < 0 or rho > n * min(D, b): return False
        for c in self.cs.get(t, ()):                                                                         # (a)
            assert c >= 0
            e = c * c * Mp - 2 * UNIT * c * b
            if (D * n - rho) * up(e) + rho * up(e + 2 * UNIT * c * D) < D * ONE: return False
        if n <= 3:                                                                                           # (b)(c)(d)
            least = small(n, b, D, rho)
            if least is None or Mp < least: return False
        return D >= b or Mp > self.smaller.get((b - D, n), -1)                                               # (e)

    # ---- columns -------------------------------------------------------------------------------------------------------
    def labels(self, t):
        return [(u, x, c) for u in self.types for x in self.xs[t, u] for c in range(min(t[0], u[0]))]

    def column_ok(self, t, nb):
        """nb: the D labels (type of u, x_uv, c_uv) of the neighbours of a colour v of type t = (D, r)."""
        twice_t = sum(c for u, x, c in nb)
        if twice_t % 2: return False
        Mp = self.M - sum(u[0] for u, x, c in nb) + twice_t // 2
        return self.residual_ok(t, Mp, sum(u[1] - x for u, x, c in nb)) and self.realisable(t, nb)

    def join_ok(self, t, p, q):
        """May neighbours of v with labels p, q be adjacent?"""
        key = (t, p[:2], q[:2])
        if key not in self.join_memo:
            self.join_memo[key] = any(self.triangle_ok((t, p[0], q[0]), (p[1], q[1], x)) for x in self.xs[p[0], q[0]])
        return self.join_memo[key]

    def three_ok(self, t, p, q, s):
        """May neighbours of v with labels p, q, s be pairwise adjacent?"""
        key = (t, p[:2], q[:2], s[:2])
        if key not in self.join_memo:
            self.join_memo[key] = any(
                self.k4_ok((t, p[0], q[0], s[0]), (p[1], q[1], s[1], x, y, z))
                for x in self.xs[p[0], q[0]] if self.triangle_ok((t, p[0], q[0]), (p[1], q[1], x))
                for y in self.xs[p[0], s[0]] if self.triangle_ok((t, p[0], s[0]), (p[1], s[1], y))
                for z in self.xs[q[0], s[0]] if self.triangle_ok((t, q[0], s[0]), (q[1], s[1], z))
                and self.triangle_ok((p[0], q[0], s[0]), (x, y, z)))
        return self.join_memo[key]

    def realisable(self, t, nb):
        """Is there a graph on the neighbours with degrees c in which all edges and triangles are possible?  (Lemma 7)"""
        left = [c for u, x, c in nb]
        D = len(nb)
        adj = [set() for _ in nb]

        def go(i, j):                               # decide the pair ij, i < j, in lexicographic order
            while i < D and left[i] == 0: i, j = i + 1, i + 2
            if i == D: return True
            if D - j < left[i]: return False
            if left[j] and self.join_ok(t, nb[i], nb[j]) and all(
                    self.three_ok(t, nb[k], nb[i], nb[j]) for k in adj[i] & adj[j]):
                left[i] -= 1; left[j] -= 1; adj[i].add(j); adj[j].add(i)
                if go(i, j + 1): return True
                left[i] += 1; left[j] += 1; adj[i].remove(j); adj[j].remove(i)
            return go(i, j + 1)
        return go(0, 1)


def sort_clique(t, x):
    """List the colours of a clique in a standard order (types increasing, then the pair numbers x as small as possible)."""
    X = {}
    for (i, j), v in zip(combinations(range(len(t)), 2), x): X[i, j] = X[j, i] = v
    return min((tuple(t[i] for i in o), tuple(X[p] for p in combinations(o, 2))) for o in permutations(range(len(t))))


def k4_patterns(r, x, N):
    """All vectors (n_P), P subset of {0,1,2,3}, of integers >= 0 with sum N, vertex numbers r and pair numbers x."""
    x01, x02, x03, x12, x13, x23 = x
    out = N - sum(r) + sum(x)                       # n_0 = out - (sum of triple numbers) + (number containing all four)
    for w in range(min(x) + 1):
        for a in range(w, min(x01, x02, x12) + 1):              # a, b, c, d: members containing 012, 013, 023, 123
            for b in range(w, min(x03, x13, x01 - a + w) + 1):
                for c in range(w, min(x23, x02 - a + w, x03 - b + w) + 1):
                    for d in range(w, min(x12 - a + w, x13 - b + w, x23 - c + w) + 1):
                        n = (out - a - b - c - d + w, r[0] - x01 - x02 - x03 + a + b + c - w,
                             r[1] - x01 - x12 - x13 + a + b + d - w, x01 - a - b + w,
                             r[2] - x02 - x12 - x23 + a + c + d - w, x02 - a - c + w, x12 - a - d + w, a - w,
                             r[3] - x03 - x13 - x23 + b + c + d - w, x03 - b - c + w, x13 - b - d + w, b - w,
                             x23 - c - d + w, c - w, d - w, w)
                        if min(n) >= 0: yield n


def positive_columns(J, t, y, bound):
    """The multisets of D labels of a colour of type t whose multipliers add up to more than bound.  Branches in which
    Lemma 4 fails even for the largest M' and rho that can still be reached are left out (Lemma 4 is monotone in both)."""
    labs = sorted(((y.get((t,) + l, 0), l) for l in J.labels(t)), reverse=True)
    n = len(labs)
    lost = [2 * u[0] - c for v, (u, x, c) in labs]              # 2M' = 2M - (sum of lost)
    inc = [u[1] - x for v, (u, x, c) in labs]                   # rho = sum of inc
    least, most = lost + [0], inc + [0]                         # the same over labs[i:]
    for i in range(n - 2, -1, -1):
        least[i], most[i] = min(lost[i], least[i + 1]), max(inc[i], most[i + 1])
    top = (J.N - t[1]) * min(t[0], J.b)                         # rho can never be larger than this
    nb = []

    def go(i, k, need, twice, rho):                 # k labels still to choose, from labs[i:], with sum > need
        if k == 0:
            yield tuple(nb); return
        for j in range(i, n):
            v, l = labs[j]
            if v * k <= need or not J.residual_ok(t, (twice - k * least[j]) // 2, min(top, rho + k * most[j])): return
            nb.append(l)
            yield from go(j, k - 1, need - v, twice - lost[j], rho + inc[j])
            nb.pop()
    return go(0, t[0], bound, 2 * J.M, 0)


def check(cert, smaller):
    """True if the certificate proves that there is no normalised jam for its (b, M, N); otherwise a string."""
    J = Pair(cert, smaller)
    b, M, N = J.b, J.M, J.N
    covered = set()
    for piece in cert["pieces"]:
        y0, y1, yv, lo, hi = piece["y0"], piece["y1"], piece.get("yV", 0), *piece.get("V", (1, 2 * M))
        y = {}
        for D, r, D2, r2, x, c, v in piece["y"]:
            s, t = (D, r), (D2, r2)
            assert s != t and (s, t, x, c) not in y
            y[s, t, x, c], y[t, s, x, c] = v, -v
        assert all(type(v) is int for v in [y0, y1, yv, *y.values()])
        for V in range(lo, hi + 1):
            if 2 * M * y0 + b * N * y1 + V * yv > 0: covered.add(V)
        for t in J.types:
            for nb in positive_columns(J, t, y, -(y0 * t[0] + y1 * t[1] + yv)):
                if J.column_ok(t, nb): return f"column {t} {nb}"
    for V in range(1, 2 * M + 1):                   # V <= 2M as degrees are >= 1; V(N-1) >= bN as each r <= N-1
        if V * (N - 1) >= b * N and V not in covered: return f"V={V} not covered"
    return True


def main():
    if not __debug__: sys.exit("run without -O: the assert statements are part of the check")
    b = 10
    upper = min(2**k + sum(((b + i) // k)**2 for i in range(k)) for k in range(1, b + 1))
    assert upper == 42
    certs = [json.load(open(f)) for f in glob.glob(os.path.join(HERE, "certs10", "*.json"))]
    certs.sort(key=lambda c: (c["b"], c["N"], c["M"]))
    smaller, done = {}, set()                       # a smaller statement is used only after its certificate has passed
    for c in certs:
        t0 = time.time()
        b1, M1, N1 = c["b"], c["M"], c["N"]
        r = check(c, dict(smaller))
        print(f"b={b1} (M,N)=({M1},{N1}): {'excluded' if r is True else r}   "
              f"[{len(c['pieces'])} piece(s), {time.time() - t0:.1f}s]", flush=True)
        if r is not True: sys.exit("FAILED")
        done.add((b1, M1, N1))
        if b1 < b:
            assert M1 < b1 * (b1 + 1) // 2          # needed for Lemma 1
            smaller[b1, N1] = max(M1, smaller.get((b1, N1), 0))
    left = [(M, 41 - M) for M in range(1, 40) if (41 - M)**M >= 2**(b * b)]
    print("pairs with M+N=41 and N^M >= 2^100:", left)
    assert 41 < b * (b + 1) // 2 and all((b, M, N) in done for M, N in left)
    print("n(2,10) = 42\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
