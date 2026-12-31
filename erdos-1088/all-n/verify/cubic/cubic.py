# Checks all numbers used in cubic.md.   usage: python3 cubic.py [data.json]
# Interval arithmetic (mpmath.iv, 30 digits) and whole numbers; ordinary floating point numbers only in the last comparison of printed values with the text.
import json, os, sys
from bisect import bisect_right
from fractions import Fraction as Fr
from math import ceil
from mpmath import iv
iv.dps = 30
I = iv.mpf


def need(ok, what):
    if not ok:
        print("NOT CLOSED:", what)
        sys.exit(1)


def le(a, b, what):                     # a <= b for all numbers of the two intervals
    need(I(a).b <= I(b).a, what)


def show(x, d=4): return "%.*f" % (d, ceil(Fr(float(I(x).b.mid)) * 10**d + Fr(1, 1000)) / 10**d)      # rounded upwards, only for printing


data = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "data.json")))
rho, sigma, N0 = I(29), I("3.2711"), I(2) * 10**12
le(I(35) ** (I(1) / 3), sigma, "sigma")
third = I(1) / 3
c2 = I(2) ** third                      # 2^(1/3)
K = I(6) ** third / (c2 - 1)
C0 = (rho / 2) ** third

# ---- 1. the table, Lemma C7 ----
T = [(int(j), I(b), Fr(b), kind, int(u), I(par), Fr(par)) for j, b, kind, u, par in data["table"]]
js = [t[0] for t in T]
need(js[0] == 2 and js[-1] == 10**6 and all(a < b for a, b in zip(js, js[1:])), "grid of the table")
need(all(s[2] >= t[2] for s, t in zip(T, T[1:])), "B_j must not increase")


def B(u): return T[bisect_right(js, u) - 1]


def w(u):                               # flat points with at least u uncounted lines
    if u == 2: return I(1)
    c = [1 / I(u * (u - 1))]
    if u > 10:
        for e in ("0.001", "0.003", "0.01", "0.03"):
            c.append(rho / 2 / ((1 - I(e)) * (u - sigma)) ** 3 + 1 / (I(e) * (u - sigma) * N0))
    return I(min(x.b for x in c))


count = {"S": 0, "P": 0}
for j, b, bq, kind, u, par, parq in T:
    name = "table entry j = %d" % j
    need(kind in count and 2 <= u and (u < j or j == u == 2), name)
    need(bq * j * j >= 190, name + ": below 190/j^2")
    count[kind] += 1
    if kind == "S":
        need(Fr(12, 100000) <= parq < 1, name + ": p")
        h = 1 - (1 - par) ** (j - 1)
        rest = w(u) + I("1.011") * iv.sqrt(I("6.006") * par) / (h * (j + 1 - u))
        if j == 2: need(I("66.066") * par.b < 1, name)
        if j == 2: le(rest / (1 - I("66.066") * par), b, name)
        else: le(I("66.066") * par * B(u)[1] + rest, b, name)
    else:
        need(j > 800 and bq * j * j >= 303 and parq >= 27, name + ": conditions")
        x, slope = b * j * j, 1 - (u - 1 + sigma) / j
        need(slope.a > 0, name + ": slope")
        for d in (par, par * c2):
            r = j * j * w(u) + 11 * B(u)[1] * d * d
            need(((x - r) * slope - C0 * K * I("1.0013") * x ** (2 * third) * d ** (-third) - I("2.002") * d).a > 0, name)
need((count["S"], count["P"]) == (822, 894), "numbers of entries %s" % count)
d = I(540)
le((1 + 1 / d) ** (2 * third), "1.0013", "d >= 540"); le(2 + 1 / d, "2.002", "d >= 540")
le(290 / (I("0.99") * (1 - sigma / 801)) ** 3 + I(10**6) * I("1.01") / (I("0.01") * N0), 303, "few lines, j <= 10^6")
most = max(t[2] * (s - 1) ** 2 for t, s in zip(T, js[1:]))
most = max(most, T[-1][2] * 10**12)
need(most <= 430, "j^2 B_j <= 430")
le(290 / (I("0.9") * (1 - sigma / 10**6)) ** 3 + 10 * (1 + sigma / 10**5), 430, "few lines, j >= 10^6")
flat = I(0)
for (lo, eta, hi) in ((I(10)**6, "0.05", "0.00001"), (N0 / 10**5, "0.3", "0.001"), (N0 / 1000, "0.9", "0.05")):
    t = 1 / (1 - 50 * sigma / 10**6); eta = I(eta)
    flat = max(flat, I((I("14.5") * 125000 * t**3 / ((1 - eta) ** 3 * lo) + 50 * I(hi) * t / eta).b), key=lambda z: z.b)
le(flat, "3.7", "flat points, j >= 10^6")
for d in (I(32), 32 * c2):
    r, x = I("3.7") + 11 * 430 * 2500 * d * d / I(10) ** 12, I(333)
    need(((x - r) * (1 - I("0.02") - sigma / 10**6) - C0 * K * I("1.0013") * x ** (2 * third) * d ** (-third) - I("2.002") * d).a > 0, "j >= 10^6")
print("Lemma C7: %d entries; B_2 = %s, B_3 = %s, B_10 = %s, B_100 = %s; max j^2 B_j <= %s" % (len(T), data["table"][0][1], data["table"][1][1], data["table"][8][1], data["table"][98][1], show(I(most.numerator) / most.denominator, 2)))

# ---- 2. the numbers Phi_R, Lemma C8 ----
S = 10**40


def h_low(p, kmax):                     # whole numbers H_k <= S(1-(1-p)^(k-1)) for k = 1, ..., kmax
    q, H = S, [0, 0]
    for k in range(2, kmax + 1):
        q = -(-q * (p.denominator - p.numerator) // p.denominator)
        H.append(S - q)
    return H


def covered(k, target, MH, lam, R1, first):
    # target <= MH(k-e) + lam(e-1)min(e,R1) for first <= e <= k (all numbers multiplied by S): the difference is convex in e up to R1 and linear after it
    top = min(k, R1)
    v = int((lam * S + MH) / (2 * lam * S))
    for e in {first, top, k, min(max(v, first), top), min(max(v + 1, first), top)}:
        if target * S > MH * (k - e) + lam * S * (e - 1) * min(e, R1): return False
    return True


total = sum(2 * (j - 1) * B(j)[2] for j in range(2, 131)) + 430
prev_R, prev = 130, Fr(data["phi_130"])
need(total <= prev, "Phi_130")
for R, R1, M, lam, value in data["phi"]:
    R, R1, M, lam, value = int(R), int(R1), Fr(M), Fr(lam), Fr(value)
    name = "Phi_%d" % R
    p = Fr(8, 5) / R
    need(R1 == prev_R < R and value >= 100 and lam * R1 >= R and 100 * N0.a * p.numerator / p.denominator >= 2 * 10**10, name + ": conditions")
    H = h_low(p, R)
    for k in range(2, R + 1):
        need(M * H[k] >= k * S and covered(k, (k - 1) * k, M * H[k], lam, R1, 2), name + ": weights, k = %d" % k)
    pi = I(p.numerator) / p.denominator
    v = I("1.011") * I(M.numerator) / M.denominator * iv.sqrt(I("6.006") * pi) + I(lam.numerator) / lam.denominator * (I("66.066") * pi * I(prev.numerator) / prev.denominator + 2)
    le(v, I(value.numerator) / value.denominator, name)
    prev_R, prev = R, value
need(prev_R == 2200 and prev <= Fr("233.94"), "Phi_2200")
print("Lemma C8: Phi_130 <= %s, Phi_2200 <= %s" % (data["phi_130"], data["phi"][-1][4]))

# ---- 3. the weights, (17) and (18) ----
R, R1, mu, p = 7000, 2200, Fr(95, 100), Fr(8, 70000)
M, lam, def2 = Fr(data["weights"]["M"]), Fr(data["weights"]["lambda"]), Fr(data["weights"]["def2"])
wt = 1 / (1 - mu / 2)
W = wt * (R + mu / 2)


def t(k): return Fr(k * (k - 1)) if k <= R else k * (W - 1) - wt * mu * R * (R + 1) / 2


need(all(t(k) == k * (k - 1) - wt * (k * (k - R) - mu * (k * (k + 1) - R * (R + 1)) / 2) for k in (7001, 9000, 123456)), "t(k)")
need(lam * R1 >= W, "lambda R' >= W")
H = h_low(p, 5 * R)
need(M * H[5 * R] >= (W - 1) * S, "M h(5R) >= W - 1")
for k in range(2, 5 * R + 1):
    need(covered(k, t(k) - (def2 if k == 2 else 0), M * H[k], lam, R1, 1), "inequality (17), k = %d" % k)
f = lambda q: I(q.numerator) / q.denominator
root = iv.sqrt(I("6.006") * f(p))
three = I("1.011") * f(M) * root + f(def2) * T[0][1] + f(lam) * (I("66.066") * f(p) * f(prev) + 4 * root)
le(three, data["weights"]["three_terms"], "the three terms")
print("inequality (17) for 2 <= k <= %d; the three terms <= %s" % (5 * R, show(three)))

# ---- 4. the sum over j, inequality (19) ----
m0, delta = f(mu), I(18)


def kappa(j, f1, f2):
    nu = I("1.6") / iv.sqrt(I(j)); m = m0 - nu - (sigma + 1) / j; out = I(0)
    need(m.a > 0, "m_j")
    for d in (delta, delta * c2):
        v = I(4) / 27 * rho / 2 * K**3 * I(f1) / (m * m * d) + I(f2) * d + d / (nu * j) + 9460 * d * d / (nu * j * j)
        if v.b > out.b: out = I(v.b)
    return out


for d, f1, f2 in ((18000, "1.0002", "2.0001"), (198, "1.0102", "2.0051")):
    le((1 + 1 / I(d)) ** 2, f1, "f1"); le(2 + 1 / I(d), f2, "f2")
s, a = I(0), R + 1                      # blocks a <= j < b
while a <= 10**9:
    b = min(a + a // 100, 10**9 + 1)
    s += kappa(a, "1.0002", "2.0001") * iv.log(I(b - 1) / (a - 1))
    a = b
k1, k2, wi = kappa(10**9, "1.0002", "2.0001"), kappa(10**9, "1.0102", "2.0051"), f(wt)
rate = wi * k1
const = wi * (s - k1 * iv.log(I(10) ** 12) + k2 * (iv.log(I(1000) / 11) + I(10) ** -8)) + I("162.51") + three
le(3 + 3 * sigma * 145 * 121 / 10**11 + I("14.5") * 122 / 10**11, "3.01", "j > M_0")
alpha, beta = I(data["rot"]["rate"]), I(data["rot"]["constant"])
le(rate, alpha, "rate"); le(rate * iv.log(N0) + const, alpha * iv.log(N0) - beta, "constant")
print("rot/N^3 <= %s ln N + (%s) <= %s ln N - %s for N >= 2*10^12" % (show(rate), show(const), data["rot"]["rate"], data["rot"]["constant"]))
le(alpha / 8, "19.35", "19.35")

# ---- 5. from Q to f2(n) ----
C, n0 = I(data["final"]["C"]), int(data["final"]["n0"])
for n in range(5, n0): le(I("8.8") * I(n) ** (I(3) / 4), C * iv.log(I(n)), "small n = %d" % n)
le(N0 + 1, C * I(n0) ** 3 * iv.log(I(n0)), "N >= 2*10^12"); le(7, iv.log(I(n0)), "ln n >= 7")


def F(l):                               # 4q/l; increases up to l = 20.6, decreases from 20.7 on
    return 3 * alpha / 2 + (alpha * (iv.log(C) + iv.log(l)) - beta + 1) / (2 * l)


def G(l):                               # bounds for A, X, A/(2(m-2)l) and max kappa*_k/N, k <= m; they decrease (A n^-3 does)
    n = iv.exp(I(l)); m1 = n ** (I(3) / 4)
    A = I("32.836") * (C * n**3 * l) ** (I(1) / 5) + I("3.02"); N = C * n**3 * l - 1
    X = (m1 + 1) ** 3 / 6 * A / (I("0.98") * N)
    return X, A / (2 * (m1 - 2) * l), (m1 + 1) ** 3 / 6 * (3 * A / (m1 - 2) + 6 * l * I("236.001") * iv.exp(X)) / N


dF = lambda l: alpha * (1 - iv.log(C) - iv.log(I(l))) + beta - 1      # sign of the derivative of F
need(dF("20.6").a > 0 and dF("20.7").b < 0, "maximum of F")
Fmax = F(I(["20.6", "20.7"])); le(Fmax, 236, "4q/l <= 236")
le(G(7)[2], "0.01", "kappa*_k <= N/100"); le(G(7)[0], "0.0053", "X"); le(G(7)[1], "3.75", "A/(2(m-2)l)")
pieces = []
for l, value in ((7, F(I(9))), (9, F(I(12))), (12, Fmax)):
    X, E, _ = G(l)
    pieces.append(value * (1 + I(10) ** -7) * iv.exp(X) + E)
for v in pieces: le(v, C * I("0.9952"), "kappa_k <= 0.9952 N")
le(I(n0 + 2) / N0, 1 - I("0.9952"), "0.9952 (N+1) < N - n")
print("kappa_k/(n^3 ln n) <= %s; 8.8 n^3.75 <= %s n^3 ln n for 5 <= n < %d" % (", ".join(show(v, 1) for v in pieces), data["final"]["C"], n0))
# the numbers named in the text
found = [data["table"][i][1] for i in (0, 1, 8, 98)] + [show(x, 2) for x in (I(most.numerator) / most.denominator, total.numerator / I(total.denominator), three)] + [show(rate), show(const, 2)] + [show(v, 1) for v in pieces]
need(found == ["53.8151", "21.9735", "1.97936", "0.0219323", "428.85", "2002.18", "396.24", "154.7283", "-1164.89", "238.5", "238.0", "237.4"], "numbers named in the text: %s" % found)
print("CLOSED")
