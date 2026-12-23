"""Checks for proof.md (plain Python 3, about a minute; add 7 as an argument to include TS1(7)).
 1. TS1(r) for r = 2 and 6 from its definition, and its known failures for r = 3, 4, 5.
 2. Plagne's covering residue a mod T(h)+1 for h = 2..80, and the exact order T(h) of {a, a+1}.
 3. The exponent-2 example in F_2^(2h), h = 2..6: reach h, exact order 2h.
"""
import sys

def T(r): return r * (r + 4) // 3

def ts1(r):
    top, b, out = T(r), [0] * (r + 1), []
    full = (1 << top) - 1                       # levels 0 .. T-1
    def present(i, j): return j <= r + 1 and b[j - i] and b[j - i] <= i
    def bad():
        succ = {v: {s for s in range(1, v + 1) if present(s, v + 1)} | ({v + 1} if v < r else set())
                for v in range(1, r + 1)}
        def core(L):
            while True:
                keep = {v for v in L if succ[v] & L and any(v in succ[u] for u in L)}
                if keep == L: return L
                L = keep
        lam = core(set(range(1, r + 1)))
        if 1 not in lam: return False
        def compatible(x, y):
            for v in lam:
                if x in succ[v] and y in succ[v]:
                    t = sorted({x + 1, y + 1, v + 2})
                    if all(present(p, q) for p in t for q in t if p < q <= r + 1): return True
            return False
        cls, todo = {1}, [1]
        while todo:
            x = todo.pop()
            for y in lam - cls:
                if compatible(x, y): cls.add(y); todo.append(y)
        return 1 in core(cls)
    def run_free():
        def has_run(s):
            for _ in range(r - 1): s &= s >> 1
            return s != 0
        gens = [(b[d], b[d] + d) for d in range(1, r + 1) if b[d]]
        seen, todo = set(), [1]
        while todo:
            s = todo.pop()
            for p, q in gens:
                t = ((s << p) | (s << q)) & full
                if t and t not in seen:
                    if has_run(t): return False
                    seen.add(t); todo.append(t)
        return True
    count = 0
    def go(d):
        nonlocal count
        if d > r:
            count += 1
            if bad() and run_free(): out.append(tuple(x or "inf" for x in b[1:]))
            return
        for x in range(0, r + 2 - d):
            b[d] = x; go(d + 1)
    go(1)
    return count, out

expected = {2: 0, 3: 1, 4: 3, 5: 2, 6: 0, 7: 0}
for r in [2, 3, 4, 5, 6] + ([7] if "7" in sys.argv[1:] else []):
    count, out = ts1(r)
    print(f"TS1({r}): {count} profiles, exceptions: {out or 'none'}")
    assert len(out) == expected[r]

for h in range(2, 81):
    N = T(h) + 1
    a = next(a for a in range(N) if len({(j * a + i) % N for j in range(1, h + 1) for i in range(j + 1)}) == N)
    assert a not in (0, N - 1)
    level, j = {a, a + 1}, 1
    while len(level) < N:
        level = {(x + y) % N for x in level for y in (a, a + 1)}; j += 1
    assert j == T(h)
print("covering residue and exact order T(h): h = 2..80 ok")

for h in range(2, 7):
    S = [1 << i for i in range(2 * h)] + [(1 << 2 * h) - 1]
    level, reach, j = set(S), set(S), 1
    while len(level) < 1 << 2 * h:
        level = {x ^ s for x in level for s in S}; j += 1
        if j <= h: reach |= level
    assert j == 2 * h and len(reach) == 1 << 2 * h
print("exponent 2, exact order 2h: h = 2..6 ok")

def exp3(d):
    u = [2] + [1] * (d - 1) if (1 - d) % 3 == 0 else [1] * d
    u0 = (1 - sum(u)) % 3; inv = 1 if u0 == 1 else 2
    b0 = tuple((-inv * x) % 3 for x in u)
    S = [b0] + [tuple(int(i == j) for j in range(d)) for i in range(d)]
    add = lambda a, b: tuple((x + y) % 3 for x, y in zip(a, b))
    level, reach, j = set(S), set(S), 1
    while len(level) < 3 ** d:
        level = {add(x, s) for x in level for s in S}; j += 1
        if j <= d: reach |= level
    assert j == 2 * d and len(reach) == 3 ** d and b0 != (0,) * d
for d in range(3, 8): exp3(d)
print("exponent 3, reach d and exact order 2d: d = 3..7 ok")
