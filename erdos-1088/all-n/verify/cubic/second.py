# Second program for the numbers of cubic.md, written from the text.   usage: python3 second.py [data.json]
# Decimal numbers with 40 digits and a safety margin; for (9), (10), (17) and Section 8 ordinary floating point numbers with a margin.
import json, math, os, sys
from decimal import Decimal as D, getcontext
import numpy as np
getcontext().prec = 40
EPS = D(10) ** -25


def stop(text):
    print("NOT CLOSED:", text)
    raise SystemExit(1)


def less(a, b, text):                   # a < b with a margin that covers the rounding errors
    if not a + EPS * (abs(a) + abs(b)) < b: stop(text)


path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "data.json")
with open(path) as handle: d = json.load(handle)
one, sig, N0 = D(1), D("3.2711"), D(2 * 10**12)
TH = one / 3
CB = D(2) ** TH
K = D(6) ** TH / (CB - 1)
C0K = D("14.5") ** TH * K

# the table as a full list of B_j, j = 0, ..., 10^6
rows = d["table"]
start = [int(r[0]) for r in rows]
if start[:199] != list(range(2, 201)) or start[-1] != 10**6: stop("grid")
index = np.zeros(10**6 + 1, dtype=np.int64)
for i, a in enumerate(start):
    if i and not start[i - 1] < a <= max(start[i - 1] + 1, int(start[i - 1] * 1.006)): stop("grid at %d" % a)
    index[a:] = i
val = [D(r[1]) for r in rows]
Bj = lambda j: val[index[j]]


def flat(u):
    if u == 2: return one
    best = one / (u * (u - 1))
    if u > 10:
        for eta in (D(1) / 1000, D(3) / 1000, D(1) / 100, D(3) / 100):
            z = (1 - eta) * (u - sig)
            best = min(best, D("14.5") / (z * z * z) + 1 / (eta * (u - sig) * N0))
    return best


def excess(x, r, u_over_j, delta):      # left side minus right side of (8)
    return (x - r) * (1 - u_over_j) - D("1.0013") * C0K * (x * x / delta) ** TH - D("2.002") * delta


for i, (j, b, kind, u, par) in enumerate(rows):
    j, b, u, par = int(j), D(b), int(u), D(par)
    last = start[i + 1] - 1 if i + 1 < len(rows) else j
    text = "table, j = %d" % j
    if i and b > val[i - 1]: stop(text + ": increases")
    if not (190 <= b * j * j and b * last * last <= 430): stop(text + ": size")
    if not 2 <= u < max(j, 3): stop(text + ": u")
    if kind == "S":
        if not D("0.00012") <= par < 1: stop(text + ": p")
        q = one
        base, e = 1 - par, j - 1        # (1-p)^(j-1) by repeated squaring
        while e:
            if e & 1: q *= base
            base *= base; e >>= 1
        tail = flat(u) + D("1.011") * (D("6.006") * par).sqrt() / ((1 - q) * (j + 1 - u))
        less(tail + D("66.066") * par * Bj(u), b, text)     # for j = 2 this is equivalent to the division by 1 - 66.066p
    elif kind == "P":
        if j <= 800 or par < 27 or b * j * j < 303: stop(text + ": conditions")
        for delta in (par, par * CB):
            less(0, excess(b * j * j, j * j * flat(u) + 11 * Bj(u) * delta * delta, (u - 1 + sig) / j, delta), text)
    else: stop(text + ": kind")
for delta in (D(32), 32 * CB):
    less(0, excess(D(333), D("3.7") + 11 * 430 * 2500 * delta * delta / D(10) ** 12, D("0.02") + sig / 10**6, delta), "j > 10^6")
for eta, small, large in (("0.05", D(10) ** 6, N0 / 10**5), ("0.3", N0 / 10**5, N0 / 1000), ("0.9", N0 / 1000, N0 / 20)):
    # 14.5*50^3/((1-eta)^3 j) + 50 j/(eta N): for j/N fixed it decreases in N, for N = N0 it is convex in j
    for j in (small, large):
        less(D("1.0005") * (D("14.5") * 125000 / (1 - D(eta)) ** 3 / j + 50 * j / (D(eta) * N0)), D("3.69"), "flat points, j > 10^6")
print("table: %d entries, B_2 = %s" % (len(rows), val[0]))


def grid_check(kmax, target, Mh, lam, R1, first, text):
    # all pairs (k,e), first <= e <= min(k,R1), and e = k: target(k) <= Mh(k)(k-e) + lam(e-1)min(e,R1)
    worst = 1e99
    e = np.arange(first, R1 + 1, dtype=np.float64)
    cost = lam * (e - 1) * e
    for k in range(2, kmax + 1):
        n = min(k, R1) - first + 1
        z = (Mh[k] * (k - e[:n]) + cost[:n]).min()
        if k > R1: z = min(z, lam * (k - 1) * R1)
        worst = min(worst, z - target(k))
    if worst < 1e-5: stop("%s: %s" % (text, worst))     # the terms are below 10^9, their rounding errors below 10^-6
    return worst


V, R1 = D(d["phi_130"]), 130
less(430 + 2 * sum((j - 1) * Bj(j) for j in range(2, 131)), V, "Phi_130")
for R, before, M, lam, new in d["phi"]:
    R, M, lam, new = int(R), D(M), D(lam), D(new)
    if int(before) != R1 or lam * R1 < R or new < 100: stop("Phi_%d: conditions" % R)
    p = D("1.6") / R
    h = -np.expm1(np.arange(-1, R, dtype=np.float64) * math.log1p(-float(p)))
    Mh = float(M) * h
    if not (Mh[2:] >= np.arange(2, R + 1) + 1e-9).all(): stop("Phi_%d: (9)" % R)
    grid_check(R, lambda k: float(k * (k - 1)), Mh, float(lam), R1, 2, "Phi_%d: (10)" % R)
    less(D("1.011") * M * (D("6.006") * p).sqrt() + lam * (D("66.066") * p * V + 2), new, "Phi_%d: (11)" % R)
    V, R1 = new, R
if R1 != 2200 or V > D("233.94"): stop("Phi_2200")
print("Phi_2200 <=", V)

g = d["weights"]
M, lam, def2, w, R = D(g["M"]), D(g["lambda"]), D(g["def2"]), D(40) / 21, 7000
W = w * (R + D("0.475"))
c = w * D("0.95") * R * (R + 1) / 2
p = D("0.8") / 7000
less(W, lam * 2200, "lambda R'"); less(W, c, "(17), large e")
h = -np.expm1(np.arange(-1, 35001, dtype=np.float64) * math.log1p(-float(p)))
if float(M) * h[35000] < float(W) - 1 + 1e-3: stop("M h(35000)")
target = lambda k: k * (k - 1.0) - (float(def2) if k == 2 else 0) if k <= R else (float(W) - 1) * k - float(c)
slack = grid_check(35000, target, float(M) * h, float(lam), 2200, 1, "(17)")
rt = (D("6.006") * p).sqrt()
three = D("1.011") * M * rt + def2 * val[0] + lam * (D("66.066") * p * V + 4 * rt)
less(three, D(g["three_terms"]), "(18)")
print("(17) holds, least difference %.5f; three terms %.4f" % (slack, three))


def kappa(j, a1, a2):
    nu = D("1.6") / D(j).sqrt()
    m = D("0.95") - nu - (sig + 1) / j
    return max(D(4) / 27 * C0K**3 * D(a1) / (m * m * x) + D(a2) * x + x / (nu * j) + 9460 * x * x / (nu * j * j) for x in (D(18), 18 * CB))


total, a = D(0), 7000                   # a < j <= b
while a < 10**9:
    b = min(a + max(1, a // 300), 10**9)
    total += kappa(a + 1, "1.0002", "2.0001") * (D(b) / a).ln()
    a = b
k1, k2 = kappa(10**9, "1.0002", "2.0001"), kappa(10**9, "1.0102", "2.0051")
rate, claim, minus = w * k1, D(d["rot"]["rate"]), D(d["rot"]["constant"])
rest = w * (total + k2 * ((D(1000) / 11).ln() + D(10) ** -8)) + D("162.51") + three
less(rate, claim, "coefficient of ln N")
less(rest + rate * (N0.ln() - 12 * D(10).ln()), claim * N0.ln() - minus, "(19)")
print("rot/N^3 <= %.4f ln N - %.3f" % (rate, rate * 12 * D(10).ln() - rest))

C, n0 = float(d["final"]["C"]), int(d["final"]["n0"])
al, be = float(claim), float(minus)
for n in range(5, n0):
    if 8.8 * n**0.75 > C * math.log(n) * (1 - 1e-12): stop("small n = %d" % n)
if n0 < 1097 or C * n0**3 * math.log(n0) < 2e12 + 1: stop("N0")


def parts(l):
    n = math.exp(l); m = n**0.75; N = C * n**3 * l
    A = 32.836 * N**0.2 + 3.02
    X = (m + 1) ** 3 / 6 * A / (0.98 * (N - 1))
    return X, A / (2 * (m - 2) * l), (al * math.log(N) - be + 1) / 2 / l


low, sup = 7.0, 0.0
while low < 60:                         # X and A/(2(m-2)l) at the left end, 4q/l at the better of both ends, with a margin
    x, y, z0 = parts(low); high = low + 0.005; z1 = parts(high)[2]
    sup = max(sup, (max(z0, z1) + 1e-3) * (1 + 1e-7) * math.exp(x) + y)
    low = high
sup = max(sup, parts(60)[2] * math.exp(parts(60)[0]) + parts(60)[1] + 1e-3)
if not sup < 0.9952 * C: stop("kappa_k <= 0.9952 N: %s" % sup)
print("kappa_k/(n^3 ln n) <= %.3f" % sup)
for n in (n0, 1500, 5000, 50000, 200000):       # the recursion of Lemma 7 itself
    N = math.floor(C * n**3 * math.log(n)); A = 32.836 * N**0.2 + 3.02
    b = 24 * (1 + 1e-7) * (al * math.log(N) - be + 1) / 8; k3 = 3 * A + b
    for k in range(4, n):
        Dk = N - k + 1
        if not k3 < Dk * (1 - 1e-9): stop("recursion for n = %d" % n)
        b = k / (k - 3) * (b * (Dk - b) if b < Dk / 2 else Dk * Dk / 4) / (Dk - k3)
        k3 = min(k / (k - 3) * k3, (k * k3 + b) / (k - 2))
    if not k3 < (N - n) * (1 - 1e-9): stop("recursion for n = %d" % n)
    print("n = %d: last value of the recursion / N = %.4f" % (n, k3 / N))
print("CLOSED")
