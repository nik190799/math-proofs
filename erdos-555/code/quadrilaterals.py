"""Exact checks for proof-quadrilaterals-all-k.md.  Needs sympy; takes about a minute.

1. identities : the polynomial identities behind (PAIR), Lemma 0, (Q), Lemma A and (D), and the
                positive coefficients used in Lemma 0.
2. table A    : conditions C1-C14 for all real t >= t0 and k >= C t^2 (positive coefficients over Q).
3. table B    : conditions C1-C14 for the remaining pairs (t, k) with t <= 15, one by one, in exact fractions.
Names follow the proof.  Prints ALL CHECKS PASSED at the end; any failure stops the program.
"""
from fractions import Fraction
from math import floor, isqrt

from sympy import QQ, Poly, expand, field, ring, simplify, solve, symbols


def identities():
    k, t, b, E, x, y, ss, sig, Y, B, Bp, W2 = symbols("k t b E x y ss sig Y B Bp W2")
    K = k + 1
    n = k * k + k + 1 - t
    P = t * K - b
    l = P - E
    # T3 with H empty gives ss = sum_L s; counting ordered pairs of low points gives W2 = sum_V w^2
    s_ll = t * l - ss + sig
    x2 = P + 2 * E + Y
    s1 = solve(B + s_ll + x2 - (t * (k + t) - K * b + t * l), ss)[0]
    assert expand(s1 - (B - (t * t - t - k * b - 2 * E - sig - Y))) == 0
    sum_t2 = (W2 - 2 * (l - ss) + l) + 2 * t * (K * l - P) - t * t * n
    pairs = (l * l - l) - (k * P - ss + sig - Bp) - (sum_t2 - (K * l - P))
    w2 = solve(pairs.subs(ss, s1), W2)[0]
    R = E**2 + (2*b - k - 3) * E + b**2 - (k + 2*t) * b + t*t*k - t**3 + 3*t*t - t
    assert expand(w2 + (B - Bp) + 2 * sig + Y - R) == 0
    sum_w = K * l - P - t * n + l
    assert expand(sum_w - (t * (k + t) - K * b - (k + 2) * E)) == 0
    # Lemma 0
    A = t * t * (k + 2) - t
    Bn = k * k + k + 1 - k * t - 2 * t
    lam0 = k**3 - 2*t*k**2 + 4*k**2 - 2*k*t*t - 5*k*t + 4*k - 4*t*t - 3*t + 3
    lam = lam0 + b * (4 * k + 2 * t + 2)
    C0 = (A - b * (k + t)) * (Bn + b)
    assert expand(n * R - sum_w**2 - (-(3*k + t + 3) * E**2 - lam * E + C0)) == 0
    g = k * (t * t * (1 + 3 * t / k) - b) * lam - k * C0
    assert expand(Poly(expand(g), b).coeff_monomial(b**2) + k * (3*k + t + 2)) == 0
    assert expand(A - t * t * (k + t) + t * (t - 1)**2) == 0
    constants = []
    for f in (Bn, lam0, (k + t) * Bn - A, g.subs(b, 0), g.subs(b, t * t)):
        p = Poly(expand(expand(f).subs({t: 1 + x, k: 5 * (1 + x) + y})), x, y)
        assert min(p.coeffs()) > 0
        constants.append(int(p.coeff_monomial(1)))
    assert constants == [24, 156, 138, 528, 540]
    # (Q): the maximum over x of (lm-1)x - x^2/(2T) has been inserted
    lm, T = symbols("lm T")
    assert simplify((1 - 1/lm) * T + (lm - 1)**2 * T / (2*lm) + t * T / (2*lm) - (lm + (t - 1)/lm) * T / 2) == 0
    # Lemma A and (D)
    I, q, r, z, L = symbols("I q r z L")
    h = I**2 - (k + q + r) * I + k * (q + r - 1) + q * r + t - 1 + L
    assert expand(k * I + (k + q - I) * (k + r - I) - (n - L) - h) == 0
    hT = h.subs(L, t * K)
    assert expand(hT.subs(I, q + r + z) - ((t-1)*k + 2*t - 1 + q*r - z * (k - q - r - z))) == 0
    print("identities: ok")


TABLE_A = """30 1 .427 .161 .15 .39 .318 .534 .702 6.553 2
19.1 1.414 .4 .17 .165 .42 .25 .45 .6 5.6 3
14 2 .458 .149 .114 .354 .061 .228 .6 6 3
11 3.16 .52 .14 .077 .321 .129 .231 .6 6 3
10 4 .547 .106 .052 .235 .144 .231 .77 13.632 3
8 9 .628 .087 .0243 .19 .069 .209 .794 14.9 4
7 25 .702 .044 .00836 .095 .023 .205 .842 8.2 4
6 1000 .81 .01 .002 .025 .01 .2 .9 6 4"""


def conditions(k, t, root, par, J, lam):
    """The quantities that have to be positive in C1-C14; root = sqrt(t)."""
    th, rh0, mu0, iota, e1, e2, alpha, q0 = par
    K = k + 1
    T = t * K
    n = k * k + k + 1 - t
    M = lambda s: s * s * (1 + 3 * s / k)
    r = t * root
    E0 = M(t)
    qs = q0 * t * t
    As = alpha * k * k
    X0 = t * (t + 1) * k + 2 * t * t
    f = lambda Q: (T + Q)**2 / k**2 + ((t + 1) * Q + X0) / k - Q
    x = t + 1 + X0 / As
    zeta = (1 + T / As)**2 + k * x / As
    l1 = n - k * k / zeta
    jmax = (t + J - 1) / J
    Ws = (2 * t + r) * K + t * t - t
    g = k - E0 - th * k
    w = Ws / g**2
    z = Ws / g * (1 + w)
    Q1 = (lam + (t - 1) / lam) * T / 2 + t * t - t
    EB = M(t + (t - 1) / J)
    Sg = E0 * J / t * (t + t / J)**2 * (1 + 3 * (t + jmax) / k)
    c = lambda y, e: t * t * K / (4 * e * (1 - e) * y * y) + Sg / ((1 - e) * y)
    rho, mu, I1 = rh0 * k, mu0 * k, iota * k
    s0 = ((t - 1) * k + 2 * t - 1) / (k - I1)
    nu = mu / (k - I1)
    kap = 1 + rho / (2 * (k - I1))
    Lb = EB + z + c(rho, e1)
    D = k - (t - 1) - mu - t * s0
    Yy = (D - Lb) / (t - 1 + nu)
    return dict(
        C1a=-f(qs), C1b=-f(As), C1c=As - qs, C2a=l1, C2b=As - l1 * x,
        C3=n - (t + 1) * (T + qs) - 2 * qs - t * (k + t) - (K + qs),
        C4=k - 5 * (t + jmax), C5a=k + 3 - E0, C5b=k + 2 * t - 2 * E0 - t * t,
        C6a=g, C6b=2 - 5 * w, C7a=k - t - I1,
        C7b=-(I1**2 - (k + 2 * rho) * I1 + k * (2 * rho - 1) + rho**2 + t - 1 + T),
        C8=k - 3 * (t - 1) - (4 * kap - 3) * rho - 2 * s0 - I1,
        C9=th * k - (2 * kap - 1) * rho - s0 - t + 1,
        C10=n - Ws - k * (E0 + z + I1 + Q1 / mu), C11=D - Lb,
        C12a=th * k - Lb, C12b=th * k - EB - z - c(Yy, e2),
        C13=(k + 1) / 2 - t - z, C14=n - Ws - (k + 1) / 2)


def table_a():
    _, u, k = field("u,k", QQ)
    R, x, y = ring("x,y", QQ)

    def shifted(p, u0, C):
        """p(u, k) with u = u0 + x and k = C u^4 + y."""
        U = x + u0
        V = C * U**4 + y
        by_k = {}
        for (i, j), c in p.terms():
            by_k.setdefault(j, {})[i] = c
        res = R(0)
        for j in range(max(by_k), -1, -1):
            row = by_k.get(j, {})
            q = R(0)
            for i in range(max(row, default=0), -1, -1):
                q = q * U + row.get(i, 0)
            res = res * V + q
        return res

    def sign(p):
        c0 = p.coeff(1)
        cs = [c for _, c in p.terms()]
        assert c0 != 0 and (all(c > 0 for c in cs) or all(c < 0 for c in cs))
        return 1 if c0 > 0 else -1

    for line in TABLE_A.split("\n"):
        v = [QQ(Fraction(s).numerator, Fraction(s).denominator) for s in line.split()]
        C, u0, par, J = v[0], v[1], v[2:10], v[10]
        assert all(p > 0 for p in par) and par[2] <= par[1] and par[4] < 1 and par[5] < 1
        found = conditions(k, u * u, u, par, J, (u * u + 1) / u)
        assert len(found) == 21
        for f in found.values():
            assert sign(shifted(f.numer, u0, C)) == sign(shifted(f.denom, u0, C))
        print("table A: C =", line.split()[0], "ok", flush=True)


TABLE_B = """1 24 29 1 307 170 165 392 426 179 649 5108
2 62 76 4 390 140 140 340 330 630 650 3050
3 120 171 6 384 157 154 382 264 250 584 2658
4 193 223 8 400 140 140 350 190 200 760 3320
5 284 349 10 432 125 109 301 197 235 659 2639
6 392 503 12 446 131 100 306 202 228 781 8773
7 511 685 14 439 120 87 280 176 220 600 4381
8 651 895 16 457 123 84 284 124 250 924 8875
9 798 1133 18 459 125 82 287 177 237 675 7640
10 969 1099 20 460 120 80 280 170 250 680 8460
11 1143 1330 22 479 119 73 270 162 242 638 4690
12 1343 1583 24 490 130 80 300 130 250 930 6380
13 1542 1858 26 478 113 66 254 128 236 860 11874
14 1839 2155 42 482 128 69 289 133 236 973 2385
15 1996 2474 30 506 93 58 208 135 247 923 10018"""


def single(t, k, s, par):
    """All conditions for one pair (t, k), with the integer versions described in the proof."""
    th, rh0, mu0, iota, e1, e2, alpha, q0 = par
    t, k = Fraction(t), Fraction(k)
    K = k + 1
    T = t * K
    n = k * k + k + 1 - t
    M = lambda a: Fraction(floor(a * a * (1 + 3 * a / k)))
    E0 = M(t)
    jB = floor(E0 / (s + 1))
    jc = -(-E0 // s)
    EB = max(M(t + i) - (s + 3) * i for i in range(jB + 1))
    Sg = s * max(M(t + i) - 4 * i for i in range(1, jc + 1))
    rK = 2 * K if t == 2 else isqrt(int(t**3 * K**2)) + 1
    lam = Fraction(2) if t <= 5 else Fraction(isqrt(int(t - 1) * 10**12) + 1, 10**6)
    qs = q0 * t * t
    As = alpha * k * k
    X0 = t * (t + 1) * k + 2 * t * t
    f = lambda Q: (T + Q)**2 / k**2 + ((t + 1) * Q + X0) / k - Q
    x = t + 1 + X0 / As
    zeta = (1 + T / As)**2 + k * x / As
    l1 = n - k * k / zeta
    Ws = 2 * T + rK + t * t - t
    g = k - E0 - floor(th * k)
    if g <= 0:
        return False
    z = 0
    while z + 1 <= g and (z + 1) * g - Fraction((z + 1) * z, 2) <= Ws:
        z += 1
    if z + 1 > g:
        return False
    Q1 = (lam + (t - 1) / lam) * T / 2 + t * t - t
    c = lambda y, e: floor(t * t * K / (4 * e * (1 - e) * y * y) + Sg / ((1 - e) * y))
    rho, mu, I1 = rh0 * k, mu0 * k, iota * k
    s0 = ((t - 1) * k + 2 * t - 1) / (k - I1)
    nu = mu / (k - I1)
    kap = 1 + rho / (2 * (k - I1))
    Lb = EB + z + c(rho, e1)
    D = k - (t - 1) - mu - t * s0
    if D <= Lb:                                                                   # C11
        return False
    Y = (D - Lb) / (t - 1 + nu)
    return all((
        mu <= rho, f(qs) < 0, f(As) < 0, qs < As, l1 > 0, l1 * x < As,            # C1, C2
        n - (t + 1) * (T + qs) - 2 * qs - t * (k + t) >= K + qs,                  # C3
        k >= 5 * (t + max(jB, jc)), E0 <= k + 3, 2 * E0 + t * t <= k + 2 * t,     # C4, C5
        I1 < k - t,                                                               # C7
        I1**2 - (k + 2 * rho) * I1 + k * (2 * rho - 1) + rho**2 + t - 1 + T < 0,  # C7
        k - 3 * (t - 1) - (4 * kap - 3) * rho - 2 * s0 >= I1,                     # C8
        (2 * kap - 1) * rho + s0 + t - 1 <= th * k,                               # C9
        n - Ws > k * (E0 + z + I1 + Q1 / mu),                                     # C10
        Lb <= th * k, EB + z + c(Y, e2) <= th * k,                                # C12
        2 * (t + z) < k + 1, n - Ws > Fraction(k + 1) / 2))                       # C13, C14


def table_b():
    start = {}
    total = 0
    for line in TABLE_B.split("\n"):
        v = list(map(int, line.split()))
        t, first, last, s = v[:4]
        par = [Fraction(q, 1000) for q in v[4:]]
        for k in range(first, last + 1):
            assert single(t, k, s, par), (t, k)
        assert not single(t, first - 1, s, par)       # the test does reject something
        C = Fraction(30) if t == 1 else Fraction(191, 10) if t <= 3 else 14 if t <= 9 else 11
        assert last + 1 >= C * t * t                   # table A takes over without a hole
        start[t] = first
        total += last - first + 1
    # the ranges stated in the theorem and the corollary
    first_k = lambda t: start[t] if t <= 15 else 10 * t * t if t < 81 else 8 * t * t
    for C, t0 in ((16, 2), (14, 3), (12, 5), (10, 9), (8, 81)):
        assert all(C * t * t >= first_k(t) for t in range(t0, 2000))
    # floor(sqrt(k)/4) = floor(sqrt(floor(k/16)))
    assert all(k >= first_k(isqrt(k // 16)) for k in range(25, 100000))
    print("table B:", total, "pairs ok")


if __name__ == "__main__":
    identities()
    table_b()
    table_a()
    print("ALL CHECKS PASSED")
