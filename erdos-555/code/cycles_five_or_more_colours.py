"""Exact checks for proof-cycles-five-or-more-colours.md. Standard library only.

Part 1 is the finite arithmetic that the proof uses: k = 5..18 (Section 4), k = 19..37 (Section 5),
the constants for k >= 38 (Section 6), and that the three ranges join.
Part 2 is a test, not a part of the proof: on legal sets with weights at a vertex, it checks the
inequalities of the proof that do not need the assumption "T is large".
All numbers are integers or fractions. Square roots are compared by squaring. Exit code 0 if all checks pass, 1 if not.

    python3 cycles_five_or_more_colours.py            run all checks
    python3 cycles_five_or_more_colours.py --faults   every planted fault must be caught
"""
import random, sys
from fractions import Fraction as F
from itertools import product

FAULT = None


class Failed(Exception):
    pass


def need(ok, what):
    if not ok:
        raise Failed(what)


def sign_root(p, q, n):
    """Sign of p+q*sqrt(n), exactly (p, q rational, n >= 0 rational)."""
    p, q, n = F(p), F(q), F(n)
    if q == 0 or n == 0:
        return (p > 0)-(p < 0)
    if p >= 0 and q > 0:
        return 1
    if p <= 0 and q < 0:
        return -1
    d = p*p-q*q*n
    s = (d > 0)-(d < 0)
    return s if p > 0 else -s


def ge(p, q, n):
    return sign_root(p, q, n) >= 0


# ---------- Part 1: the arithmetic of the proof ----------

def g_hub(k, mu, rho):
    """G(b,a) >= rho for all types with a hub and p = a+b >= 2."""
    for b in range(1, k+1):
        for a in range(0, k-b+1):
            if a+b >= 2:
                need(ge((1-mu)*b-mu*a/2-rho, 2, mu*(a+b-1)), ('hub type', k, b, a))


def hubless(k, mu, rho, z, wmax):
    """min over 0 < w <= wmax of mu/w+(a-1)w-mu*a/2 is >= rho, a = k-z."""
    a = k-z
    if wmax*wmax*(a-1) <= mu:                       # the function decreases up to wmax
        need(mu/wmax+(a-1)*wmax-mu*a/2 >= rho, ('type without hub', k, z))
    else:
        need(ge(-mu*a/2-rho, 2, mu*(a-1)), ('type without hub', k, z))


def section4(ks):
    for k in ks:
        n = k*k-k+1                                 # g = k-sqrt(n), T* = k-1+sqrt(n)
        need(sign_root(k-F(1, 2), -1, n) < 0, ('g < 1/2', k))
        need(sign_root(k-F(2, 5), -1, n) > 0, ('g > 2/5', k))
        mu = F(4, 9)
        rho = {5: F(14, 9), 6: F(206, 125)}.get(k, F(5, 3))
        if FAULT == 'rho5' and k == 5:
            rho = F(5, 3)
        g_hub(k, mu, rho)
        hubless(k, mu, rho, 0, F(3, 2)/(k-1))       # (2) with g < 1/2
        hubless(k, mu, rho, 1, F(1, 2)/(k-2))
        # (T*)(rho-1-g) > 2(rho-1) with T* = k-1+r, g = k-r, r = sqrt(n)
        c = rho-1-k
        need(sign_root((k-1)*c+n-2*(rho-1), k-1+c, n) > 0, ('root', k))
        # second count: b >= 2, then b = 1
        for b in range(2, k+1):
            for a in range(0, k-b+1):
                need((2+F(a, 4))**2 <= 4*F(1, 2)*(F(3*b, 2)+a-1), ('b >= 2', k, b, a))
        for a in range(2, k):
            need((F(3, 2)+F(a, 4))**2 <= 2*a, ('b = 1', k, a))
            need(F(a, 64) <= F(17, 64), ('pure colour', k, a))
        need((F(7, 4)-F(34, 100))**2 < 2, 'a = 1')
        need(sign_root(k-F(8, 25), -1, n) >= 0, ('Theorem 2 gives Theorem 1', k))


ROWS = [(19, 26, F(4, 9), F(5, 3)), (27, 30, F(39, 100), F(1663, 1000)), (31, 34, F(7, 20), F(1658, 1000)),
        (35, 36, F(33, 100), F(1653, 1000)), (37, 37, F(163, 500), F(3305, 2000))]


def section5(ks):
    g = F(8, 25)
    for k in ks:
        row = [r for r in ROWS if r[0] <= k <= r[1]]
        need(len(row) == 1, ('one row for each k', k))
        mu, rho = row[0][2:]
        if FAULT == 'row' and k == 27:
            mu, rho = ROWS[0][2:]
        g_hub(k, mu, rho)
        hubless(k, mu, rho, 0, (1+g)/(k-1))
        hubless(k, mu, rho, 1, g/(k-2))
        need(0 < g < rho-1 and (2*k-1-g)*(rho-1-g) > k*(rho-1), ('root', k))


def section6(k0):
    """The constants for all k >= k0. Every inequality is monotone in k, as explained in the text."""
    g, rho = F(8, 25), F(8259, 5000)
    mu = F(3, 2*(k0-1))
    th = 1-mu/2
    need(mu < 1, 'mu')
    need(ge(-mu*k0/2-rho, 1, 6), 'no hub, a = k')
    need(ge(-F(3, 4)-rho, 1, 6*(1-F(1, k0-1))), 'no hub, a = k-1')
    need(ge(-F(3, 4)*F(k0+2, k0-1), 1, 6), '(2,k-2)')
    need(ge(-F(3, 2)*F(k0, k0-1)+rho*(k0-2)/2, 1, 6), '(k,0)')
    need(rho <= 1+th and rho/2 < 2*th, 'rho and theta')
    need(rho*rho <= 8*th*(2-rho), 'discriminant (N)')
    need(rho-1-2*g > 0 and k0*(rho-1-2*g) > (1+g)*(rho-1-g), 'root')


def arithmetic():
    r4, r5, k6 = range(5, 19), range(19, 38), 38
    if FAULT == 'range4':
        r4 = range(5, 20)
    if FAULT == 'range5':
        r5 = range(19, 39)
    if FAULT == 'range6':
        k6 = 37
    if FAULT == 'gap':
        r5 = range(19, 37)
    section4(r4)
    section5(r5)
    section6(k6)
    need(sorted(list(r4)+list(r5)) == list(range(5, k6)), 'the ranges join')
    print('arithmetic for k = 5..18, k = 19..37 and k >= 38: all checks passed')


# ---------- Part 2: tests on legal sets ----------
# A type is a tuple of pairs (label, 2*value), one for each colour.

def meets(x, y):
    return [i for i in range(len(x)) if x[i][0] == y[i][0] and x[i][1]+y[i][1] >= 2]


def vertex(P, obj):
    """Exact simplex method (Bland's rule) for max obj*w, all loads <= 1, w >= 0. Returns the weights."""
    labels = sorted({(i, t[i][0]) for t in P for i in range(len(t)) if t[i][1]})
    m, n = len(labels), len(P)
    A = [[F(P[j][i][1], 2) if P[j][i][0] == L else F(0) for j in range(n)]
         + [F(int(r == q)) for q in range(m)] + [F(1)] for r, (i, L) in enumerate(labels)]
    c = [F(v) for v in obj]+[F(0)]*(m+1)
    base = [n+r for r in range(m)]
    while True:
        e = next((j for j in range(n+m) if c[j] > 0), None)
        if e is None:
            break
        rat = [(A[r][-1]/A[r][e], base[r], r) for r in range(m) if A[r][e] > 0]
        _, _, r = min(rat)
        pv = A[r][e]
        A[r] = [v/pv for v in A[r]]
        for q in range(m):
            if q != r and A[q][e]:
                f = A[q][e]
                A[q] = [u-f*v if v else u for u, v in zip(A[q], A[r])]
        f = c[e]
        c = [u-f*v if v else u for u, v in zip(c, A[r])]
        base[r] = e
    w = [F(0)]*n
    for r in range(m):
        if base[r] < n:
            w[base[r]] = A[r][-1]
    return w


def random_type(k, nlab, rnd):
    if rnd.random() < .5:                           # mostly halves
        t = [rnd.choices((0, 1, 2), (1, 8, 1))[0] for _ in range(k)]
    else:
        q = rnd.random()
        t = [rnd.choices((0, 1, 2), (1-q, .7*q, .5*q))[0] for _ in range(k)]
    if not any(t):
        t[rnd.randrange(k)] = 2
    return tuple((rnd.randrange(nlab), v) for v in t)


def plane(q):
    """q prime or q = 4: the points of the affine plane, one colour for each parallel class. q+1 colours."""
    if q == 4:
        mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
        line = lambda s, x, y: mul[s][x] ^ y
    else:
        line = lambda s, x, y: (s*x+y) % q
    return [tuple((line(s, x, y), 1) for s in range(q))+((x, 1),) for x in range(q) for y in range(q)]


def legal_set(k, rnd, start, tries, cap):
    """Greedy random legal set. start: types to keep; types derived from chosen ones are tried often."""
    P = list(start)
    nlab = rnd.choice((1, 2, 2, 3))
    for _ in range(tries):
        if len(P) >= cap:
            break
        if P and rnd.random() < .7:                 # mix two chosen types and change a value
            x, y = rnd.choice(P), rnd.choice(P)
            t = [rnd.choice((u, v)) for u, v in zip(x, y)]
            for _ in range(rnd.randrange(3)):
                i = rnd.randrange(k)
                t[i] = (t[i][0], rnd.randrange(3))
            t = tuple(t)
            if not any(v for _, v in t):
                continue
        else:
            t = random_type(k, nlab, rnd)
        if t not in P and all(meets(t, x) for x in P):
            P.append(t)
    return P


SEEN = {}
SPECIAL = ('pure type and type without hub', 'all types have a hub', '(1,1)-types at two labels', 'fat types',
           'labels with o < alpha^2', 'two labels with thin types', 'labels with (N)')


def count(name):
    SEEN[name] = SEEN.get(name, 0)+1


def test_set(P, w):
    """All statements of Sections 2-6 that hold for every legal set at a vertex."""
    k = len(P[0])
    P, w = zip(*[(x, v) for x, v in zip(P, w) if v > 0])
    n = len(P)
    T = sum(w)
    hub = [sum(v == 2 for _, v in x) for x in P]
    half = [sum(v == 1 for _, v in x) for x in P]
    lab = {}
    for j, x in enumerate(P):
        for i, (L, v) in enumerate(x):
            lab.setdefault((i, L), [[], [], []])[v].append(j)
    W = lambda js: sum((w[j] for j in js), F(0))
    HQI = {L: (W(c[2]), W(c[1]), W(c[0])) for L, c in lab.items()}
    full = [L for L, (H, Q, I) in HQI.items() if 2*H+Q == 2]
    need(all(2*H+Q <= 2 for H, Q, I in HQI.values()), 'loads')
    need(n <= len(full), '(V)')
    need(T <= 2*k, 'T <= 2k')
    M = [[len(meets(x, y)) for y in P] for x in P]
    hh = [[sum(x[i] == y[i] and x[i][1] == 2 for i in range(k)) for y in P] for x in P]
    need(all(M[x][y] >= max(1, hh[x][y]) for x in range(n) for y in range(n)), 'legal')
    pairs = [(x, y) for x in range(n) for y in range(n) if x != y]
    E1 = sum((hub[x]+half[x]-1)*w[x]**2 for x in range(n))
    E2 = sum((M[x][y]-1)*w[x]*w[y] for x, y in pairs)
    D = {L: H*(2-H)+Q*(2-2*H-Q)+2*I*(1-H) for L, (H, Q, I) in HQI.items()}
    if FAULT == 'D':
        D = {L: v-HQI[L][1]*HQI[L][2] for L, v in D.items()}
    need(T*(2*k-T) == sum(D.values())+E1+E2, '(1)')
    need(all(D[L] >= H*(2-H) >= H for L, (H, Q, I) in HQI.items()), 'D')
    # 3.2, 3.3
    pure = {}
    for x in range(n):
        if hub[x] == 1 and half[x] == 0:
            i = next(i for i in range(k) if P[x][i][1] == 2)
            pure.setdefault(i, set()).add(P[x][i][0])
    need(all(len(s) == 1 for s in pure.values()), 'pure: one label')
    for x in range(n):
        if hub[x] == 0:
            z = k-half[x]
            need(T+(k-1-z)*w[x] <= 2*k-z, 'no hub: weight')
            sH = sum(HQI[i, P[x][i][0]][0] for i in range(k))
            need(sH <= 2*k-T if z <= 1 else True, 'no hub: hub weights')
            need(all(P[x][i][0] in s for i, s in pure.items()), 'pure label at a type without hub')
            if pure:
                count('pure type and type without hub')
        if hub[x] == 1:
            i = next(i for i in range(k) if P[x][i][1] == 2)
            need(i not in pure or P[x][i][0] in pure[i], 'one hub in a pure colour')
    # first count
    for mu in (F(4, 9), F(33, 100)):
        c = [((1-mu)*hub[x]-mu*half[x]/2)*w[x]+mu+(hub[x]+half[x]-1)*w[x]**2 for x in range(n)]
        need(T*(2*k-T) >= sum(c), '(3)')
    # second count
    S = [F(1, 2)+(hub[x]-2)*w[x]+(half[x]-1+F(hub[x], 2))*w[x]**2-F(half[x], 4)*w[x] for x in range(n)]
    need(T*(2*k-2-T) >= sum(S)+sum((M[x][y]-1-F(hh[x][y], 2))*w[x]*w[y] for x, y in pairs), '(6)')
    if min(hub) >= 1 and k <= 18:
        count('all types have a hub')
        loss = [F(0)]*k
        one = [x for x in range(n) if hub[x] == 1]
        for i in range(k):
            for L in {P[x][i][0] for x in one if P[x][i][1] == 2}:
                J = [x for x in one if P[x][i] == (L, 2)]
                loss[i] += sum((w[x]*w[y] for x in J for y in J if x < y and M[x][y] == 1), F(0))-sum(S[x] for x in J)
            need(loss[i] <= (1 if FAULT != 'loss' else F(-1, 2)), 'loss of a colour')
        need(T*(T-(2*k-2)) <= sum(loss), 'second count')
        need(T*(T-2*k+2) <= k, 'Theorem 2, second part')
    for i in range(k):
        J = [x for x in range(n) if hub[x] == 1 and half[x] == 1 and P[x][i][1] == 2]
        need(W(J) <= 2, '(1,1)-types')
        if len({P[x][i][0] for x in J}) > 1:
            count('(1,1)-types at two labels')
    # third count, with the mu of Section 6 for this k. (N) needs k >= 38 for the rho of Section 6,
    # so for small k it is tested with rho = 3/2, which satisfies the two conditions of 6.4.
    mu = F(3, 2*(k-1))
    th, rho = 1-mu/2, F(3, 2)
    e = [(hub[x]+half[x]-1)*w[x]**2+mu*(1-w[x]*(hub[x]+F(half[x], 2))) for x in range(n)]
    need(T*(2*k-T) >= sum(H*(2-H) for H, Q, I in HQI.values())+sum(e)+E2, '(7)')
    G = F(0)
    low = [0]*k
    AL = {}
    for (i, L), c3 in lab.items():
        A = [x for x in c3[2] if hub[x] == 1]
        thin = [x for x in A if w[x]*half[x] <= 2]
        al, f, be = W(thin), W(A)-W(thin), W(c3[2])-W(A)
        mm = {}
        for x in thin:
            for d in range(k):
                if P[x][d][1] == 1:
                    mm[d, P[x][d][0]] = mm.get((d, P[x][d][0]), F(0))+w[x]
        o = sum((v*v for v in mm.values()), F(0))
        inner = sum((M[x][y]-1)*w[x]*w[y] for x in thin for y in thin if x != y)
        need(sum(e[x] for x in thin)+inner >= th*o, 'thin')
        need(all(e[x] >= 2*th*w[x] for x in A if x not in thin), 'fat')
        if len(thin) < len(A):
            count('fat types')
        H = HQI[i, L][0]
        g = H*(2-H)+th*o+2*th*f-rho*(al+f+be/2)
        need(g >= -(rho-1), '(C)')
        need(rho*rho <= 8*th*(2-rho) and rho <= 1+th, 'conditions of 6.4')
        if o >= al*al:
            count('labels with (N)')
            need(g >= 0, '(N)')
        if o < al*al:
            low[i] += 1
            count('labels with o < alpha^2')
        AL.setdefault(i, []).append((al, mm, o))
        G += g
    need(max(low) <= 1, 'one label of a colour')
    for i, ls in AL.items():
        for a in range(len(ls)):
            for b in range(a):
                need(ls[a][0]*ls[b][0] <= sum((v*ls[b][1].get(q, 0) for q, v in ls[a][1].items()), F(0)), 'half-half')
                if ls[a][0]*ls[b][0] > 0:
                    count('two labels with thin types')
    need(T*(2*k-T) >= G+sum(rho*w[x]*F(hub[x], 2) for x in range(n) if hub[x] > 1)
         + sum(rho*w[x] for x in range(n) if hub[x] == 1)+sum(e[x] for x in range(n) if hub[x] != 1), '(8)')
    # the theorems
    need(T <= 2*k-F(33, 25), 'Theorem 1')
    if k <= 18:
        need(sign_root(T-k+1, -1, k*k-k+1) <= 0, 'Theorem 2')
    return T


def tests(rounds, seed):
    rnd = random.Random(seed)
    top = {}
    for k, q, r in ((5, 4, rounds), (6, 5, rounds), (7, None, rounds), (8, 7, rounds//5), (12, 11, rounds//30)):
        for t in range(r):
            start, u = [], t % 6
            if u in (0, 3) and q:                   # a part of a plane, then other types
                pl = plane(q)
                start = rnd.sample(pl, rnd.choice((3, 6, len(pl)//2, len(pl)-2)))
            elif u in (0, 3):                       # k = 7: a plane for 6 colours and a pure type of colour 7
                pl = [x+((0, 0),) for x in plane(5)]
                start = rnd.sample(pl, rnd.choice((12, 20, 25)))+[tuple((0, 0) for _ in range(6))+((0, 2),)]
            elif u == 1:                            # some pure types
                start = [tuple((0, 2*(i == j)) for i in range(k)) for j in rnd.sample(range(k), rnd.randrange(1, k))]
            elif u == 2:                            # types with one hub and one half, two hub labels
                rest = lambda: tuple((rnd.randrange(2), 0) for _ in range(k-2))
                start = [((0, 2), (0, 1))+rest(), ((1, 2), (0, 1))+rest()]
            elif u == 5:                            # types with one hub in colour 1 and many halves, two hub labels
                for _ in range(300):
                    x = ((rnd.randrange(2), 2),)+tuple((rnd.randrange(2), rnd.choice((0, 1, 1, 1))) for _ in range(k-1))
                    if len(start) < 10 and x not in start and all(meets(x, y) for y in start):
                        start.append(x)
            P = legal_set(k, rnd, start, 400, max(14, len(start)+6))
            obj = [1]*len(P) if t % 2 else [rnd.randrange(1, 6) for _ in P]
            T = test_set(P, vertex(P, obj))
            top[k] = max(top.get(k, 0), T)
        if q:                                       # the whole plane has T = 2k-2
            pl = plane(q)
            need(all(meets(x, y) for x in pl for y in pl), 'plane')
            need(test_set(pl, [F(2, q)]*(q*q)) == 2*k-2, 'plane: T')
    need(all(SEEN.get(v) for v in SPECIAL), 'every special case occurs')
    print('tests on legal sets passed; largest T seen:', {k: str(v) for k, v in top.items()})
    print('how often the special cases occurred:', SEEN)


def main():
    global FAULT
    if '--faults' in sys.argv:
        bad = 0
        for f in ('rho5', 'row', 'range4', 'range5', 'range6', 'gap', 'D', 'loss'):
            FAULT = f
            try:
                if f in ('D', 'loss'):
                    tests(60, 1)
                else:
                    arithmetic()
                print('NOT CAUGHT:', f)
                bad = 1
            except Failed as x:
                print('caught', f, ':', x)
        return bad
    try:
        arithmetic()
        tests(300, 555)
    except Failed as x:
        print('CHECK FAILED:', x)
        return 1
    print('ALL CHECKS PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())
