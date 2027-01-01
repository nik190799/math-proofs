#!/usr/bin/env python3
"""Exact arithmetic for twenty-three and twenty-four colours (q = 22, 23).

The proof is in ../proof-cycles-twenty-three-colours.md and
../proof-cycles-twenty-three-colours-cases.md; "the text" means these pages.
Run from the top folder of the repository:
    python3 erdos-555/code/cycles_twenty_three_colours.py        both cases
    python3 erdos-555/code/cycles_twenty_three_colours.py 23     23 colours only
    python3 erdos-555/code/cycles_twenty_three_colours.py 24     24 colours only

For every number f = 0, ..., q + 1 of free colours the program recomputes the
local costs of an atom, checks the side conditions, runs the tests named in
the text and prints the margin of each test with the setting that gives it:
1000 tau and, where Lemma 9 is used, 1000 (lambda, kappa, eta).  Everything is
a fraction; square roots are replaced by rational bounds on the unfavourable
side.  Printed margins are rounded down.  The exit status is 0 only if every
row and every test is present, every side condition holds and every margin is
positive.  Standard library only.
"""
import sys
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import isqrt

SCALE = 10 ** 9
SQRT2_UP = Q(1414214, 10 ** 6)      # larger than the square root of 2


class Failure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Failure(message)


def root_down(x):
    x = Q(x)
    return Q(isqrt(x.numerator * SCALE * SCALE // x.denominator), SCALE)


def root_up(x):
    return root_down(x) + Q(1, SCALE)


def pos(x):
    return x if x > 0 else Q(0)


def pairs(n):
    return n * (n - 1) // 2


def base(q, f, t):
    """The constant B(f)."""
    return (1 + 2 * (t - t * t)) * (f - 1) - q * (1 - t) ** 2


def saving_max(a, t):
    """M(a) = max of a x - ((x - t)^+)^2 over 0 <= x <= 1."""
    if a <= 0:
        return Q(0)
    x = min(Q(1), t + a / 2)
    return a * x - pos(x - t) ** 2


# --------------------------------------------------------- costs from Lemma T

def variance(q, b, l):
    """The bound E(b', l) of Lemma T."""
    return (Q(b, 48) + Q(l, 2)
            - (Q(b, 12) - Q(l, 2)) ** 2 / (Q(q + 1 - b, 2) + Q(b, 3)))


def f_low(b, H, z):
    """Lower bound for F(b, H)."""
    if b <= 0:
        return H
    if H * H <= z * b:
        return root_down(4 * z * b)
    return H + z * b / H


class Costs:
    """Lower bounds for the values of Lemma T over all index choices."""

    def __init__(self, q, f, t, extra=False):
        z = t * t
        self.q, self.f, self.r, self.t, self.z = q, f, q + 1 - f, t, z
        self.B = base(q, f, t)
        self.n0 = q + f - 1
        self.kappa = 2 * q - 8 - Q(q + f + 1, 2)
        E = {(b, l): variance(q, b, l)
             for b in range(q + 2) for l in range(q + 2 - b)}
        most = {(0, l): E[0, l] for l in range(q + 2)}
        for b in range(1, q + 2):
            for l in range(q + 2 - b):
                most[b, l] = max(most[b - 1, l], E[b, l])
        cost, cost3, pure = {}, {}, {}
        low = {}          # least value, by m and by k' + l > 0
        self.a0 = Q(0)    # cost of an atom without centre, k' + l >= q
        for m in range(q + 2):
            for k in range(q + 2 - m):
                H = pos(Q(2 * k + 1 - q - f + m, 2))
                for l in range(q + 2 - m - k):
                    if m == 0 and k + l < (q - 1 if f <= q else q):
                        continue
                    for e in range(k + 1):
                        C = ((1 - z) * m - 2 - 2 * (t - z) - z * k / 2 + e
                             + (2 - z) * l)

                        def value(var):
                            return C + f_low(m - 1 + k - Q(9 * e, 16) - var,
                                             H, z)

                        G = value(most[k - e, l])
                        key = (m, k + l > 0)
                        low[key] = min(low.get(key, G), G)
                        if m == 0 and k + l >= q:
                            self.a0 = max(self.a0, -G)
                        if m != 1 or k + l == 0:
                            continue
                        j = k + l
                        cost[j] = max(cost.get(j, -G), -G)
                        if extra:
                            G3 = G
                            if j <= 2 and l == 0 and e == 0:
                                G3 = value(min(most[k, 0],
                                               Q(1, 160) + Q(j - 1, 48)))
                            cost3[j] = max(cost3.get(j, -G3), -G3)
                            if k - e >= 1:
                                Gp = value(most[k - e - 1, l])
                                pure[j] = max(pure.get(j, -Gp), -Gp)
        self.low = low
        self.psi = {j: pos(c) for j, c in cost.items()}
        self.p1 = self.psi[1]
        self.v = max(self.psi[j] for j in range(2, q + 1))
        self.w = max(self.psi[j] for j in range(3, q + 1))
        self.h = min([Q(1)] + [g for (m, _), g in low.items() if m >= 3])
        self.gamma = min(self.h, low[(2, True)])
        if extra:
            self.p0 = pos(cost3[1])
            self.v0 = max(pos(cost3[j]) for j in range(2, q + 1))
            self.pure = {j: max(c, Q(-2)) for j, c in pure.items()}
        self.side_conditions()

    def side_conditions(self):
        q, f, t = self.q, self.f, self.t
        name = "f=%d: " % f
        require(0 <= f <= q + 1, name + "range")
        require(0 < t < 1 and (1 + t) ** 2 >= 2, name + "tau >= sqrt2 - 1")
        require(all(g >= -2 for g in self.low.values()), name + "values >= -2")
        require((1, False) in self.low and (0, True) in self.low,
                name + "all index choices present")
        require(min(self.low[(2, False)], self.low[(2, True)]) >= 0,
                name + "values >= 0 for two centres")
        require(self.h >= 0, name + "values >= 0 for three centres")
        require(self.p1 >= self.v >= self.w >= 0 and self.v > 0,
                name + "p1 >= v > 0")
        kappa = self.kappa if f < q else Q(q - 9)
        require(kappa > max(self.h, 2 * self.v), name + "kappa")
        if 1 <= f <= q - 2:
            require(self.gamma > 0, name + "gamma > 0")
        if 3 <= f <= q - 2:
            require(self.h > self.v, name + "h > v")
            require(self.v * (q - 1) + self.p1 * f - self.B
                    < self.kappa - self.v, name + "delta + xi < 1")

    # ------------------------------------------------- the payment lemma
    def payments(self):
        """Triples p, beta(p), nu(p) for 40 values of p, and nu_3(p)."""
        if not hasattr(self, "_pay"):
            t, out = self.t, []
            for i in range(1, 41):
                x = 1 - (1 - t) * Q(i, 40)            # x = sqrt(1 - p)
                p = 1 - x * x
                beta = p - 2 * t + 2 * t * x
                nu = min([Q(1)] + [g - m * p / 2
                                   for (m, other), g in self.low.items()
                                   if m >= 2 and (m, other) != (2, False)])
                nu3 = min([Q(2)] + [g - m * p / 2
                                    for (m, _), g in self.low.items()
                                    if m >= 3])
                if min(beta, nu) > 0:
                    out.append((p, beta, nu, nu3))
            require(out, "f=%d: no payment" % self.f)
            self._pay = out
        return self._pay

    def paid(self, units, singles=0):
        """The number Pi(units, singles) of the text."""
        return max([Q(0)] + [units * min(beta, nu) - singles * p / 2
                             for p, beta, nu, _ in self.payments()])

    # ------------------------------------------ prices of one free colour
    def root_j(self, j):
        """upper bound for tau sqrt(j)"""
        return self.t * root_up(j)

    def save1(self, x):
        """max of x L - ((L - tau sqrt 2)^+)^2 over 0 <= L <= 1, or 0."""
        if x <= 0:
            return Q(0)
        k = self.root_j(2)
        L = min(Q(1), k + x / 2)
        return x * L - pos(L - k) ** 2

    def save2(self, j, x):
        """max of x L - sigma_j(L) over 0 <= L <= 1, or 0."""
        if x <= 0:
            return Q(0)
        if j > 5 or 2 * j + 2 > self.q + self.f:
            return x
        k = self.root_j(j)
        L = min(Q(1), (k + x / 2) / 2)
        return x * L - pos(2 * L - k) ** 2 / 2

    def group1(self, j1, c1, shift, floor=Q(0)):
        """o_1 of the text: the most expensive outside group beside one
        representative; costs are raised by shift, a free place earns floor"""
        if j1 != 2:
            return pos(c1 + shift - floor)
        return max(self.save1(c1 + shift - floor), pos(self.w + shift - floor))

    def group2(self, c1, shift, floor=Q(0)):
        """o_2 of the text: the same beside two or more representatives"""
        return max([Q(0)] + [self.save2(j, self.psi[j] + shift - floor)
                             for j in range(2, self.q + 1)
                             if self.psi[j] <= c1])

    def lists(self):
        """What the lists of Lemma 4 give.
        Active colours: (g, index of the most expensive outside group, c1, c2,
        b0, whether two or more representatives are possible).
        Inactive colours: for g groups and m full groups the pairs
        (cost of the m most expensive groups, rho)."""
        if hasattr(self, "_lists"):
            return self._lists
        q, f, r, psi = self.q, self.f, self.r, self.psi
        self.L = L = min(q - 1, 1 + (2 * q - 1) // r)
        act, ina = set(), {}
        for j in range(2, q + 1):
            for m in (0, 1):
                ina.setdefault((1, m), set()).add(
                    (m * psi[j], 2 * q - max(2, q - j)))
        for g in range(2, L + 1):
            X = min(g, max(2, 2 * q - (g - 1) * r))
            for js in index_lists(q, g, f, r):
                if js[0] > 1:
                    cs = sorted((psi[j] for j in js), reverse=True)
                    rest = 2 * q - sum(max(2, q - j) for j in js)
                    for m in range(X + 1):
                        ina.setdefault((g, m), set()).add((sum(cs[:m]), rest))
                    continue
                o = sorted(js[1:], key=lambda j: -psi[j])
                act.add((g, o[0], psi[o[0]], psi[o[1]] if g > 2 else Q(0),
                         min(js[1], f - 1), g == 2 or js[1] >= 3))

        def worse(x, y):
            return (x[0] == y[0] and (x[1] == 2) >= (y[1] == 2)
                    and x[2] <= y[2] and x[3] <= y[3] and x[4] <= y[4]
                    and x[5] <= y[5])

        for key, pts in ina.items():
            ina[key] = [x for x in pts
                        if not any(y != x and y[0] >= x[0] and y[1] >= x[1]
                                   for y in pts)]
        keep = []
        for x in sorted(act):
            if any(worse(x, y) for y in keep):
                continue
            keep = [y for y in keep if not worse(y, x)] + [x]
        self._lists = keep, ina
        return self._lists

    def prices(self):
        act, ina = self.lists()
        p1, v, t = self.p1, self.v, self.t
        active, inactive = {1: p1}, {}
        for g, j1, c1, c2, b0, many in act:
            c = v + 2 * c2 + saving_max(p1 - v - c2, t) + self.group1(
                j1, c1, Q(0), c2)
            if b0 >= 2 and many:
                o = self.group2(c1, Q(0), c2)
                c = max(c, v + 2 * c2 + o, p1 + (2 - Q(1, b0)) * c2 + o)
            active[g] = max(active.get(g, Q(0)), c)
        for (g, m), pts in ina.items():
            inactive[g] = max([inactive.get(g, Q(0))] + [c for c, _ in pts])
        self.act, self.ina = active, inactive
        self.P, self.U = max(active.values()), max(inactive.values())
        self.PU = max(self.P, self.U)
        self.A = 2 * v + 2 * saving_max(p1 - v, t)
        self.A1 = self.pair_price()
        self.pair = max(self.A, self.A1, 2 * self.U)

    def price_two(self, c0):
        """pi_p(2) of Lemma 10 for c0 = p / 2"""
        act, _ = self.lists()
        p1, psi, t = self.p1, self.psi, self.t
        v = max(self.v, c0)
        require(c0 <= p1, "payment: p/2 <= p1")
        best = Q(0)
        for js in index_lists(self.q, 2, self.f, self.r):
            if js[0] > 1:
                best = max(best, sum(max(psi[j], c0) for j in js))
                continue
            j, c1 = js[1], psi[js[1]]
            best = max(best, v + saving_max(p1 - v, t) + c0
                       + self.group1(j, c1, Q(0), c0))
            if min(j, self.f - 1) >= 2:
                best = max(best, p1 + c0 + self.group2(c1, Q(0), c0))
        return best

    # ------------------------------------------------- the weighted count
    def one_label(self, lam, kap, mult):
        """V_mult of Lemma 9: a label of one representative only"""
        act, _ = self.lists()
        p1, v, t = self.p1, self.v, self.t
        x = lam - kap * mult
        best = max(v + saving_max(p1 - v - kap, t), p1)
        for g, j1, c1, c2, b0, many in act:
            y = pos(c2 + x) if g > 2 else Q(0)
            best = max(best, v + 2 * y + saving_max(p1 - v - kap - y, t)
                       + self.group1(j1, c1, x, y))
            if b0 >= 2 and many:
                o = self.group2(c1, x, y)
                best = max(best, v + 2 * y + o,
                           p1 - kap / b0 + (2 - Q(1, b0)) * y + o)
        return best + 2 * kap

    def shared_label(self, n, lam, kap):
        """V(E) of Lemma 9 for a class of n >= 2 colours"""
        p1, v, w, t = self.p1, self.v, self.w, self.t
        a, b = max(v + lam, kap), max(w + lam, kap)
        many = max(p1, max(v, p1 - b / 2) + self.save2(2, v - w))
        return lam * min(n, pairs(n)) + max(
            n * many + 2 * b,
            (n - 1) * p1 + 2 * a + v + saving_max(p1 - v - a, t))

    def weighted_count(self, d, lam, kap, eta):
        """Margin of Lemma 9 for d active colours and no empty colour."""
        require(0 <= lam <= self.gamma and min(kap, eta) >= 0,
                "Lemma 9: multipliers")
        q, s = self.q, self.f - d
        _, ina = self.lists()
        two = self.one_label(lam, kap, 2)
        one = self.one_label(lam, kap + eta, 1) - 2 * eta
        shared = {c: self.shared_label(c, lam, kap) for c in range(2, d + 1)}
        options = set()           # (K_k, m_k, two groups?) for one colour of I
        for (g, m), pts in ina.items():
            value = max(c + eta * rest for c, rest in pts)
            value += 2 * eta * (g - m)
            if g == 1:
                value += lam
            else:
                value += lam * m + (g - m) * pos(lam - kap * m)
            options.add((value, m, g == 2))
        options = [o for o in options
                   if not any(x != o and x[0] >= o[0] and x[1] <= o[1]
                              and x[2] >= o[2] for x in options)]
        known, worst = {}, None
        for choice in combinations_with_replacement(sorted(options), s):
            total = sum(o[0] for o in choice)
            for x, y in combinations(choice, 2):
                total += lam * (max(Q(1), 2 - Q(x[1] + y[1], 2))
                                if x[2] and y[2] else 1)
            full = tuple(o[1] for o in choice)
            if full not in known:
                known[full] = self.best_partition(
                    d, full, lam, kap, one, two, shared)
            total += known[full]
            worst = total if worst is None else max(worst, total)
        return self.B + lam * (q - 1 + s) - worst

    @staticmethod
    def best_partition(d, full, lam, kap, one, two, shared):
        """Largest sum over the labels E for all partitions of d colours."""
        term = {}
        for c in range(1, d + 1):
            extra = [pos(lam * c - kap * m) for m in full]
            if c > 1:
                term[c] = shared[c] + sum(extra)
            else:
                term[c] = two + sum(extra)
                if extra:                  # the label lies in a colour of I
                    term[c] = max(term[c], one + sum(extra) - min(extra))
        best = [Q(0)]
        for n in range(1, d + 1):
            best.append(max(best[n - c] + term[c] for c in range(1, n + 1)))
        return best[d]

    def pair_price(self):
        """A_1 of Lemma P: an active and an inactive colour."""
        f, t, p1, v, w = self.f, self.t, self.p1, self.v, self.w
        out = max(3 * v + pos(p1 - 2 * v), p1 + v)
        if f == 3:
            return out
        e, c = v - w, t * SQRT2_UP
        extra = Q(2, 3) * (e * c + e * e / 4)

        def phi(x):
            return pos(x - c) ** 2 / x

        for i in range(20):
            a, b = 1 + Q(i, 20), 1 + Q(i + 1, 20)
            require(e * b - (2 - b) * phi(Q(2)) - (2 * a - 2) * phi(a)
                    <= extra, "f=%d: Lemma P beyond the cap" % f)
        return max(out, p1 + 3 * w / 2 + extra, v + 2 * w + extra,
                   p1 + (2 - Q(1, f - 2)) * w)


def index_lists(q, g, f, r):
    """Nondecreasing index lists allowed by (a)-(d) of Lemma 4; index 1 at
    most once."""
    La = [0] + [max(2, q - j) for j in range(1, q + 1)]
    wa = [0] + [max(0, j - f + 1) for j in range(1, q + 1)]

    def extend(prefix, start, s1, s2, s3):
        if len(prefix) == g:
            for a in range(g):
                for b in range(a):
                    if (s2 - wa[prefix[a]] - wa[prefix[b]]
                            > prefix[a] + prefix[b] - 2):
                        return
            yield prefix
            return
        for j in range(start, q + 1):
            n1, n2, n3 = s1 + La[j], s2 + wa[j], s3 + max(La[j], wa[j])
            if n1 >= 2 * q or n2 > r or n3 > 2 * q:
                continue
            yield from extend(prefix + (j,), max(j, 2), n1, n2, n3)

    yield from extend((), 1, 0, 0, 0)


def bad_blocks(q, n):
    """Largest number of bad blocks if the colour has n centre blocks or more."""
    b = 0
    while b < 3 and (b + 1) * (q + 2) + 4 * max(0, n - b - 1) < 4 * q:
        b += 1
    return b


def payment(c, units, blocks, cost=None):
    """The number Gamma of the text: the least value over all integers o >= 0
    of the best gain over p, if the mass O is between o and o + 1.  For
    o > units the gain increases with o.  cost(p, mu) is the part of the
    costs that depends on p."""
    worst = None
    for o in range(max(units, 0) + 2):
        n = max(o, units - bad_blocks(c.q, max(0, blocks - o)))
        gains = [] if cost else [Q(0)]
        for p, beta, nu, _ in c.payments():
            mu = min(beta, nu)
            gains.append(mu * n + (nu - mu) * o - (cost(p, mu) if cost else 0))
        gain = max(gains)
        worst = gain if worst is None else min(worst, gain)
    return worst


def paid_units(c, groups, singles):
    """Payment with one empty colour and no external pair, f = 3: numbers of
    groups of the colours with several groups, number of the others."""
    return pos(payment(
        c, c.n0 - 2 * singles - sum(g + (2 if g == 2 else 1) for g in groups),
        c.n0 - 1 - singles - sum(groups), lambda p, mu: singles * p / 2))


def empty_and_pair(c):
    """One empty colour and an external pair, f <= 9, test (60)."""
    f, n0, big = c.f, c.n0, max(4, c.L + 1)
    e, out = pairs(f - 1), []
    for s1 in range(f):
        several = f - 1 - s1
        gain = payment(c, n0 - big * several - 2 * s1 - e,
                       n0 - 1 - s1 - c.L * several - e,
                       lambda p, mu: s1 * p / 2)
        out.append(c.B - (f - 3) * c.PU - c.pair + pos(gain))
    return min(out)


def empty_no_pair(c):
    """One empty colour, no external pair, 4 <= f <= 9, test (59)."""
    f = c.f
    price = {g: max(c.act.get(g, Q(0)), c.ina.get(g, Q(0)))
             for g in range(1, c.L + 1)}
    two = {p: c.price_two(p / 2) for p, _, _, _ in c.payments()}
    out = []
    for several in range(f):
        s1 = f - 1 - several
        for gs in combinations_with_replacement(range(2, c.L + 1), several):
            n2 = sum(1 for g in gs if g == 2)
            high = sum(price[g] for g in gs if g > 2) + s1 * c.p1
            gain = payment(
                c, c.n0 - 2 * s1 - 2 * n2 - sum(g + 1 for g in gs if g > 2),
                c.n0 - 1 - s1 - sum(gs),
                lambda p, mu: n2 * max(two[p], price[2] + mu))
            out.append(c.B - high + max(gain, -n2 * price[2]))
    return min(out)


# ------------------------------------------------------- at most three free

def row0(q, t):
    c = Costs(q, 0, t)
    return {"all atoms have three centres": c.B + (q - 1) * c.h}


def row1(q, t):
    c = Costs(q, 1, t)
    return {"ordinary atoms present": c.B + (q - 1) * c.gamma - c.p1,
            "no ordinary atom": c.B + max(
                nu3 + (q - 4) * min(beta, nu)
                for p, beta, nu, nu3 in c.payments())}


def row2(q, t):
    c = Costs(q, 2, t, True)
    B, g, p1, v, n0 = c.B, c.gamma, c.p1, c.v, c.n0
    cost = 2 * c.v0 + saving_max(c.p0 - c.v0, t)
    centre = max(min(B + (n0 - 2 - T) * g - p1 - v,
                     B + c.paid(n0 - 2 - bad_blocks(q, T + 1)) - cost)
                 for T in range(9, n0 - 1))
    selected = None
    for o in range(n0 + 1):                     # O between o and o + 1
        bad = bad_blocks(q, max(0, n0 - 4 - o))
        best = B + o * g - p1 - v
        for p, beta, nu, _ in c.payments():
            mu = min(beta, nu)
            for y, more in ((Q(0), (nu - mu) * o), (nu - mu, 2 * (nu - mu))):
                W = max([Q(0)] + [c.pure[j] + mu + y * Q(3 - j, 2)
                                  for j in range(2, q + 1)])
                best = max(best, B + (n0 - bad) * mu + more - 2 * W
                           - saving_max(c.pure[1] + mu + y - W, t))
        selected = best if selected is None else min(selected, best)
    return {"no ordinary atom": B,
            "both colours represented": B + (n0 - 4) * g - 2 * (p1 + v),
            "one colour, one group": B + c.paid(n0 - 5, 1) - p1,
            "common centre block": centre,
            "common pure block": min(   # both cases with the same tau
                selected, B + c.paid(n0 - 4) - c.z * max(c.psi.values()))}


def row3(q, t):
    c = Costs(q, 3, t, True)
    c.prices()
    B, g, p1, v, n0 = c.B, c.gamma, c.p1, c.v, c.n0
    require(c.L == 3, "f=3: at most three groups")
    two = min(paid_units(c, x, 0) for x in ((2, 2), (2, 3), (3, 3)))
    cost = 2 * (v + c.v0 + saving_max(c.p0 - v, t))
    no_edge = max(min(B + (n0 - 6 - T) * g - 2 * c.P,
                      B + c.paid(n0 - 7 - bad_blocks(q, T - 1)) - cost)
                  for T in range(11, n0 - 5))
    return {"all colours represented": B + (n0 - 12) * g - 3 * c.PU,
            "two or more empty colours": B - c.PU,
            "one empty, external pair": empty_and_pair(c),
            "one empty, both with one group":
                B + paid_units(c, (), 2) - 2 * p1,
            "one empty, one with one group":
                B + min(paid_units(c, (k,), 1) for k in (2, 3))
                - c.PU - p1,
            "one empty, one not multiple": B + two - c.PU - max(p1, c.U),
            "one empty, a directed edge":
                B + two - p1 - 3 * v - pos(p1 - 2 * v),
            "one empty, no edge": no_edge}


# ------------------------------------------------------- four and more free

def row_middle(q, f, t, multipliers):
    """4 <= f <= q - 3.  Lemma 9 is used for the numbers d of active colours
    for which (31) has a margin of at most 1/10, if f - d <= 7."""
    c = Costs(q, f, t)
    c.prices()
    if f <= 9:
        out = {"one empty, no external pair": empty_no_pair(c),
               "one empty, external pair": empty_and_pair(c)}
    else:
        out = {"one empty, no external pair": c.B - (f - 1) * max(
                   [c.p1] + [max(c.act.get(g, Q(0)), c.ina.get(g, Q(0)))
                             for g in range(2, c.L + 1)]),
               "one empty, external pair": c.B - (f - 3) * c.PU - c.pair}
    out["two or more empty colours"] = c.B - (f - 2) * c.PU
    for d in range(f + 1):
        best = c.B - d * c.P - (f - d) * c.U, "(31)"
        if best[0] <= Q(1, 10) and f - d <= 7:
            for x in multipliers:
                lam, kap, eta = (Q(a, 1000) for a in x)
                m = c.weighted_count(d, lam, kap, eta)
                if m > best[0]:
                    best = m, "Lemma 9 (%d,%d,%d)" % x
        out["d=%d, no empty colour" % d] = best
    return out


def few_anchors(c, d, T=Q(0)):
    """Test (39) with the number theta of Section 10: d active colours; T is
    the mass of the atoms without centre that are not users (zero for two or
    more anchors)."""
    q, f, r, psi, p1, t = c.q, c.f, c.r, c.psi, c.p1, c.t
    s, best = f - d, None
    root = t * SQRT2_UP
    for lam in range(-1, r if r or s else 4):
        low = [psi[j] for j in range(2, q - lam)]
        v, w = max(low), max(low[1:])
        high = [psi[q - i] for i in range(lam + 1)]
        top = max([v] + high)
        for i in range(17):
            rho = (v - w) * Q(i, 16)
            u = min(Q(1), (root + rho / 2) / 2)
            x = min(Q(1), root + rho / 2)
            theta = max(Q(0), rho * u - pos(2 * u - root) ** 2 / 2,
                        rho * x - pos(x - root) ** 2
                        - (p1 - top) + saving_max(p1 - top, t))
            N = [max([v - rho] + high[a:]) for a in range(lam + 2)]
            high_cost = sum((N[a] - N[a + 1])
                            * (4 + 4 * a + (s * (r // (r - a)) if s else 0))
                            for a in range(lam + 1))
            m = (c.B - v * c.n0 - (p1 - v) * d - pos(c.a0 - v) * T
                 + rho * (q - 1 - f + d - T) - theta * d - high_cost)
            best = m if best is None else max(best, m)
    return best


def row_few(q, f, t):
    """f = q - 2 and f = q - 1."""
    c = Costs(q, f, t)
    return {"d=%d, losses" % d: few_anchors(c, d) for d in range(f + 1)}


# ------------------------------------------------------- at most one anchor

C40 = Q(344, 1000)          # the constant in (40), larger than 6 - 4 sqrt 2
SCORE_B = Q(3, 20)          # the number b in (4) for one anchor


def centreless(c):
    """f >= q: the mass T of the atoms without centre that are not users is
    larger than 4."""
    f, B, v, p1, a0, n0 = c.f, c.B, c.v, c.p1, c.a0, c.n0
    require((6 - C40) ** 2 <= 32, "constant of (40)")
    require(a0 > v, "f=%d: a0 > v" % f)

    def reps(T):
        return (T * T + 2 * T) / (T - C40)

    require(Q(6, 5) ** 2 < 2 * C40 * (Q(6, 5) + 1) and reps(Q(6, 5)) < 6
            and reps(Q(4)) < Q(33, 5), "bound for A")
    return {"centreless mass at most 3/5":
                min(few_anchors(c, d, Q(3, 5)) for d in range(f + 1)),
            "centreless mass 3/5 to 6/5":
                min(B - v * n0 - (p1 - v) * min(Q(f), reps(Q(12 + i, 20)))
                    - (a0 - v) * Q(13 + i, 20) for i in range(12)),
            "centreless mass 6/5 to 4":
                B - v * n0 - (p1 - v) * Q(33, 5) - (a0 - v) * 4}


def row_one(q, t, b):
    out = centreless(Costs(q, q, t))
    require(Q(2, q) <= b <= 1 and 2 * b * (q - 1) > 1, "one anchor: b")
    unit = Q(0)
    for j in range(1, q + 1):
        for m in range(1, j + 2):
            if (m, j) != (1, 1):
                L = 1 + (j + 2) * b + (1 - m) * (1 - b)
                unit = max(unit, L - 2 * root_down(2 * b * j))
    require(1 + 3 * b - 2 * root_down(2 * b) <= Q(q - 2, 2),
            "one anchor: users")
    out["sum of the scores"] = (4 * ((q - 2) * b - 1) - 1
                                - (2 * q + 2) * unit)
    return out


def row_none(q, t, t2, b):
    """No anchor; t2 and b are the numbers used with (F)."""
    out = centreless(Costs(q, q + 1, t))
    J = 5
    require(4 * (J + 1) >= q, "no anchor: J")
    out["an atom of small index"] = min(
        Q(4 * max(0, (q - 2 - j) // 2), q) - 3 + 4 * root_down(Q(j, q))
        for j in range(J + 1, q + 1))
    z = t2 * t2
    require(2 * (2 * t2 * (root_up(2) - 1) - 1 + z / 4) <= b <= 1
            and b >= Q(2, q), "no anchor: condition on b")

    def Psi(m, l):
        return (2 + 2 * (t2 - z) - (1 - z) * m + z * l / 2
                - 2 * t2 * root_down(max(0, m - 1 + l)))

    def value(m, j):
        L = 1 + (j + 2) * b + (1 - m) * (1 - b)
        return Psi(m, j + 1 - m) + L / 2 - root_down(2 * b * j)

    P0 = value(1, 1)
    V0 = max(value(m, j) for j in range(1, q + 1)
             for m in range(1, j + 2) if (m, j) != (1, 1))
    W0 = Psi(0, q) + (1 - (q - 2) * b) / 2
    F0 = Psi(0, q + 1) + b / 2
    require(P0 >= V0 >= W0 and F0 >= V0 > 0, "no anchor: order of constants")
    B = base(q, q + 1, t2)
    c = min(F0 - W0, Q(q - 3, 4))
    V3 = max(value(m, j) for j in range(3, q + 1) for m in range(1, j + 2))
    require(V3 >= W0 and F0 >= V3, "no anchor: order for index 3")
    out["no representative, index <= 2"] = B - 2 * q * V0 - 6 * (F0 - V0)
    out["no representative, index >= 3"] = (B - 2 * q * V3
                                            - 2 * (J + 1) * (F0 - V3))
    out["some representative"] = min(
        B - (V0 * (2 * q - T) + (P0 - V0) * d + F0 * T - c * d * (T - 2))
        for T in (4, 2 * q) for d in (1, q + 1))
    return out


# --------------------------------------------------------------------- rows

# For each f the settings: 1000 tau and, for 4 <= f <= q - 3, triples
# 1000 (lambda, kappa, eta).  Different cases may use different settings.
SETTINGS = {
    22: [
        [(776,)],  # f = 0
        [(768,)],  # f = 1
        [(768,)],  # f = 2
        [(752,)],  # f = 3
        [(746, (329, 180, 0))],  # f = 4
        [(732, (328, 230, 0))],  # f = 5
        [(718, (326, 180, 0), (81, 50, 0))],  # f = 6
        [(706, (325, 230, 0), (250, 250, 0), (112, 125, 0))],  # f = 7
        [(694, (324, 180, 0), (128, 130, 0), (116, 136, 0))],  # f = 8
        [(688, (323, 230, 0), (160, 130, 0), (100, 100, 0))],  # f = 9
        [(680, (322, 230, 0), (166, 130, 0), (91, 85, 0))],  # f = 10
        [(668, (320, 230, 0), (97, 85, 0), (100, 106, 0))],  # f = 11
        [(660, (319, 230, 0), (97, 86, 0), (78, 68, 0))],  # f = 12
        [(655, (318, 230, 0), (78, 60, 0))],  # f = 13
        [(648, (260, 130, 0), (78, 61, 0), (62, 56, 0))],  # f = 14
        [(644, (160, 211, 0), (62, 44, 0))],  # f = 15
        [(636, (147, 80, 0), (60, 42, 0))],  # f = 16
        [(636, (147, 218, 0))],  # f = 17
        [(628,)],  # f = 18
        [(618,)],  # f = 19
        [(632,)],  # f = 20
        [(628,)],  # f = 21
        [(628,)],  # f = 22
        [(646,)],  # f = 23
    ],
    23: [
        [(772,)],  # f = 0
        [(766,)],  # f = 1
        [(752,), (792,)],  # f = 2
        [(754,)],  # f = 3
        [(708, (325, 300, 0)), (732,)],  # f = 4
        [(694, (324, 300, 0)), (718,), (730,)],  # f = 5
        [(680, (322, 180, 0)), (704,), (720,)],  # f = 6
        [(668, (231, 231, 0)), (692,), (704,)],  # f = 7
        [(676, (178, 235, 0)), (684,), (704,)],  # f = 8
        [(666, (135, 105, 0)), (678, (85, 91, 0))],  # f = 9
        [(662, (125, 125, 0)), (666, (97, 74, 0), (110, 129, 0)),
         (678,)],  # f = 10
        [(658, (97, 98, 0)), (662, (81, 62, 6), (97, 68, 9))],  # f = 11
        [(654, (87, 81, 0), (100, 81, 3)), (658, (66, 49, 6))],  # f = 12
        [(649, (68, 63, 6), (72, 49, 10))],  # f = 13
        [(642, (62, 56, 6), (72, 54, 9))],  # f = 14
        [(634, (47, 35, 9)), (638, (43, 25, 12))],  # f = 15
        [(626, (28, 23, 12)), (630, (50, 35, 12))],  # f = 16
        [(618, (43, 35, 12))],  # f = 17
        [(606, (0, 80, 0)), (610, (25, 29, 16))],  # f = 18
        [(598, (0, 31, 16)), (602, (18, 31, 19))],  # f = 19
        [(590, (0, 31, 19))],  # f = 20
        [(622,)],  # f = 21
        [(622,)],  # f = 22
        [(622,)],  # f = 23
        [(642,)],  # f = 24
    ],
}
NO_ANCHOR = {22: (Q(565, 1000), Q(210, 1000)),      # tau and b used with (F)
             23: (Q(560, 1000), Q(200, 1000))}


def tests_of_row(q, f, t, multipliers):
    if f <= 3:
        return (row0, row1, row2, row3)[f](q, t)
    if f <= q - 3:
        return row_middle(q, f, t, multipliers)
    if f <= q - 1:
        return row_few(q, f, t)
    if f == q:
        return row_one(q, t, SCORE_B)
    return row_none(q, t, *NO_ANCHOR[q])


def number_of_tests(q, f):
    if f <= 3:
        return (1, 2, 5, 8)[f]
    if f <= q - 3:
        return f + 4
    if f <= q - 1:
        return f + 1
    return 4 if f == q else 7


def run_row(q, f):
    """name of the test: (margin, 1000 tau, method), best setting for each"""
    best, names = {}, None
    for tau, *multipliers in SETTINGS[q][f]:
        tests = tests_of_row(q, f, Q(tau, 1000), multipliers)
        require(names in (None, set(tests)), "f=%d: tests differ" % f)
        names = set(tests)
        for name, x in tests.items():
            margin, method = x if isinstance(x, tuple) else (x, "")
            if name not in best or margin > best[name][0]:
                best[name] = margin, tau, method
    require(len(best) == number_of_tests(q, f), "f=%d: test missing" % f)
    return best


def down(x):
    """x rounded down to four decimals."""
    n = (x * 10 ** 4).__floor__()
    sign = "-" if n < 0 else ""
    return "%s%d.%04d" % (sign, abs(n) // 10 ** 4, abs(n) % 10 ** 4)


def run(q):
    good, least = True, {}
    print("%d colours, q = %d" % (q + 1, q))
    for f in range(q + 2):
        if f >= len(SETTINGS[q]):
            print("f=%d MISSING ROW" % f)
            good = False
            continue
        try:
            tests = run_row(q, f)
        except Failure as err:
            print("f=%d FAILED SIDE CONDITION %s" % (f, err))
            good = False
            continue
        label = min(tests, key=lambda name: tests[name][0])
        least[f] = tests[label][0]
        closed = least[f] > 0
        good = good and closed
        print("f=%d r=%d margin=%s %s (%s)"
              % (f, q + 1 - f, down(least[f]),
                 "closed" if closed else "OPEN", label))
        for name, (margin, tau, method) in tests.items():
            print(("    %-32s %8s  %d %s"
                   % (name, down(margin), tau, method)).rstrip(), flush=True)
    if good and sorted(least) == list(range(q + 2)):
        print("%d colours: all %d rows closed, smallest margin %s"
              % (q + 1, len(least), down(min(least.values()))))
        return True
    print("%d colours: NOT ALL ROWS CLOSED" % (q + 1))
    return False


def main(argv):
    cases = argv or ["23", "24"]
    if any(a not in ("23", "24") for a in cases):
        print("the arguments can be 23 and 24")
        return 2
    return 0 if all([run(int(a) - 1) for a in cases]) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
