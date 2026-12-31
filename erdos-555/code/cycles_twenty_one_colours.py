#!/usr/bin/env python3
"""Exact arithmetic for twenty-one and twenty-two colours (q = 20 and q = 21).

The proof is in ../proof-cycles-twenty-one-colours.md and
../proof-cycles-twenty-one-colours-cases.md; "the text" means these two pages.
Run from the top folder of the repository:
    python3 erdos-555/code/cycles_twenty_one_colours.py          both cases
    python3 erdos-555/code/cycles_twenty_one_colours.py 21       21 colours only
    python3 erdos-555/code/cycles_twenty_one_colours.py 22       22 colours only

For every number f = 0, ..., q + 1 of free colours the program recomputes the
local costs of an atom, checks the side conditions, runs the tests named in
the text and prints the margin of each test.  Everything is a fraction; square
roots are replaced by rational bounds on the unfavourable side.  Printed
margins are rounded down.  The exit status is 0 only if every row is present,
every side condition holds and every margin is positive.  Standard library
only.
"""
import sys
from fractions import Fraction as Q
from itertools import combinations_with_replacement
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
    """M(a) = max of a x - ((x - t)_+)^2 over 0 <= x <= 1."""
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
        self.a0 = Q(0)    # cost of an atom without centre, k' + l = q
        for m in range(q + 2):
            for k in range(q + 2 - m):
                H = pos(Q(2 * k + 1 - q - f + m, 2))
                for l in range(q + 2 - m - k):
                    if m == 0 and k + l < q - 1:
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
                        if m == 0 and k + l == q:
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
        require(0 <= f <= q, name + "range")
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
        """Best payment for so many units, singles colours with one group."""
        return max([Q(0)] + [units * min(beta, nu) - singles * p / 2
                             for p, beta, nu, _ in self.payments()])

    # ------------------------------------------ prices of one free colour
    def prices(self):
        q, f, r, psi, t = self.q, self.f, self.r, self.psi, self.t
        p1, v, w = self.p1, self.v, self.w
        self.L = L = min(q - 1, 1 + (2 * q - 1) // r)
        active, inactive = {1: p1}, {1: v}
        for g in range(2, L + 1):
            for js in index_lists(q, g, f, r):
                costs = sorted((psi[j] for j in js if j > 1), reverse=True)
                if js[0] > 1:
                    k = min(g, max(2, 2 * q - (g - 1) * r))
                    inactive[g] = max(inactive.get(g, Q(0)), sum(costs[:k]))
                    continue
                c1, c2 = (costs + [Q(0)])[:2]
                c = v + c1 + c2 + saving_max(p1 - v - c2, t)
                b0 = min(js[1], f - 1)
                if b0 >= 2 and g == 2:
                    c = max(c, p1 + max(w, (v * t * SQRT2_UP + v * v / 4) / 2))
                if b0 >= 2 and g >= 3 and js[1] >= 3:
                    c = max(c, v + c1 + c2, p1 + c1 + (1 - Q(1, b0)) * c2)
                active[g] = max(active.get(g, Q(0)), c)
        self.act, self.ina = active, inactive
        self.P, self.U = max(active.values()), max(inactive.values())
        self.PU = max(self.P, self.U)
        self.A = 2 * v + 2 * saving_max(p1 - v, t)
        self.A1 = self.pair_price()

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


def units(c, groups, singles):
    """Units of payment with one empty colour: the least value over all O."""
    q = c.q
    U0 = c.n0 - 2 * singles - sum(g + (2 if g == 2 else 1) for g in groups)
    top = c.n0 - 1 - singles - sum(groups)
    return max(0, min(max(o, U0 - bad_blocks(q, max(0, top - o)))
                      for o in range(max(U0, 0) + 1)))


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
    for o in range(n0):
        bad = bad_blocks(q, max(0, n0 - 3 - o))
        for p, beta, nu, _ in c.payments():
            mu = min(beta, nu)
            for y in (Q(0), nu - mu):
                W = max([Q(0)] + [c.pure[j] + mu + y * Q(3 - j, 2)
                                  for j in range(2, q + 1)])
                x = (B + (n0 - bad) * mu + 2 * y - 2 * W
                     - saving_max(c.pure[1] + mu + y - W, t))
                x = min(x, B + o * g - p1 - v)
                selected = x if selected is None else max(selected, x)
    return {"no ordinary atom": B,
            "both colours represented": B + (n0 - 4) * g - 2 * (p1 + v),
            "one colour, one group": B + c.paid(n0 - 5, 1) - p1,
            "common centre block": centre,
            "common pure block, residual":
                B + c.paid(n0 - 4) - c.z * max(c.psi.values()),
            "common pure block, selected": selected}


def row3(q, t):
    c = Costs(q, 3, t, True)
    c.prices()
    B, g, p1, v, n0 = c.B, c.gamma, c.p1, c.v, c.n0
    require(c.L == 3, "f=3: at most three groups")
    two = c.paid(min(units(c, x, 0) for x in ((2, 2), (2, 3), (3, 3))))
    cost = 2 * (v + c.v0 + saving_max(c.p0 - v, t))
    no_edge = max(min(B + (n0 - 6 - T) * g - 2 * c.P,
                      B + c.paid(n0 - 7 - bad_blocks(q, T - 1)) - cost)
                  for T in range(11, n0 - 5))
    return {"all colours represented": B + (n0 - 12) * g - 3 * c.PU,
            "two or more empty colours": B - c.PU,
            "one empty, external pair": B - max(c.A, c.A1, 2 * c.U),
            "one empty, both with one group":
                B + c.paid(units(c, (), 2), 2) - 2 * p1,
            "one empty, one with one group":
                B + min(c.paid(units(c, (k,), 1), 1) for k in (2, 3))
                - c.PU - p1,
            "one empty, one not multiple": B + two - c.PU - max(p1, c.U),
            "one empty, a directed edge":
                B + two - p1 - 3 * v - pos(p1 - 2 * v),
            "one empty, no edge": no_edge}


# ------------------------------------------------------- four and more free

def all_active(c):
    q, f, p1, v, w = c.q, c.f, c.p1, c.v, c.w
    e = v - w
    b1 = max(Q(0), e - (p1 - v), e / 2 - w)
    b2 = max(Q(0), e - (p1 - v), (e - w) / 2)
    return c.B - f * p1 - max(w * (2 * f - q + 1) + f * b1,
                              w * (f - 4) + f * b2)


def one_empty(c):
    """One colour without ordinary atoms, no external pair: least margin over
    the numbers of groups of the other colours.  Payments only for f <= 9."""
    f = c.f
    price = {g: max(c.act.get(g, Q(0)), c.ina.get(g, Q(0)))
             for g in range(2, c.L + 1)}
    margins = []
    for several in range(f):
        singles = f - 1 - several
        if f > 9:
            margins.append(c.B - several * max(price.values())
                           - singles * c.p1)
            continue
        for gs in combinations_with_replacement(range(2, c.L + 1), several):
            margins.append(c.B - sum(price[g] for g in gs) - singles * c.p1
                           + c.paid(units(c, gs, singles), singles))
    return min(margins)


def pair_test(c, d):
    """Lemma 6 of the text for d active colours, d < f."""
    f, B, L = c.f, c.B, c.L
    s = f - d
    lam = [c.gamma * Q(a, 16) for a in range(17)]
    JA = {x: max(p + x * g for g, p in c.act.items()) for x in lam}
    JI = {x: max(p + x * g for g, p in c.ina.items()) for x in lam}

    def T(E, a, b, price):
        if a > d or b > s:
            return None
        return max(B + x * (c.n0 - E - (a + b) * L) - (d - a) * JA[x]
                   - (s - b) * JI[x] - price for x in lam)

    out = [T(pairs(s), 0, 0, Q(0))]
    if d >= 1:
        out.append(T(pairs(f) - pairs(d), 1, 1, c.A1))
    if d >= 2:
        out += [T(1 + pairs(f - 2), 2, 0, c.A),
                T(pairs(f), 3, 0, 2 * c.p1), T(pairs(f), 2, 1, 2 * c.p1)]
    return min(x for x in out if x is not None)


def few_anchors(c, d, T=Q(0)):
    """Section 10 of the text: d active colours; T is the mass of the atoms
    without centre that are not users (zero for two or more anchors)."""
    q, f, r, psi, p1, t = c.q, c.f, c.r, c.psi, c.p1, c.t
    s, best = f - d, None
    root = t * SQRT2_UP
    for lam in range(-1, r):
        low = [psi[j] for j in range(2, q - lam)]
        v, w = max(low), max(low[1:])
        high = [psi[q - i] for i in range(lam + 1)]
        top = max([v] + high)
        for i in range(17):
            rho = (v - w) * Q(i, 16)
            u = min(Q(1), (root + rho / 2) / 2)
            theta = max(Q(0), rho * u - pos(2 * u - root) ** 2 / 2,
                        2 * rho - (p1 - top) + saving_max(p1 - top - rho, t))
            N = [max([v - rho] + high[a:]) for a in range(lam + 2)]
            high_cost = sum((N[a] - N[a + 1])
                            * (4 + 4 * a + s * (r // (r - a)))
                            for a in range(lam + 1))
            m = (c.B - v * c.n0 - (p1 - v) * d - pos(c.a0 - v) * T
                 + rho * (q - 1 - f + d - T) - theta * d - high_cost)
            best = m if best is None else max(best, m)
    return best


def row_middle(q, f, t):
    """4 <= f <= q - 3."""
    c = Costs(q, f, t)
    c.prices()
    out = {"all active": all_active(c),
           "one empty, no external pair": one_empty(c),
           "one empty, external pair":
               c.B - (f - 3) * c.PU - max(c.A, c.A1, 2 * c.U),
           "two or more empty colours": c.B - (f - 2) * c.PU}
    for d in range(f):
        total = c.B - d * c.P - (f - d) * c.U
        if total > 0:
            out["d=%d, total" % d] = total
        else:
            out["d=%d, pairs" % d] = pair_test(c, d)
    return out


def row_few(q, f, t):
    """f = q - 2 and f = q - 1."""
    c = Costs(q, f, t)
    return {"d=%d, losses" % d: few_anchors(c, d) for d in range(f + 1)}


# --------------------------------------------------------------- one anchor

C20 = Q(344, 1000)          # the constant in (40), larger than 6 - 4 sqrt 2


def row_one(q, t, b):
    c = Costs(q, q, t)
    B, v, p1, a0, n0 = c.B, c.v, c.p1, c.a0, c.n0
    require((6 - C20) ** 2 <= 32, "constant of (40)")
    require(a0 > v, "one anchor: a0 > v")
    small = min(few_anchors(c, d, Q(3, 5)) for d in range(q + 1))

    def reps(T):
        return (T * T + 2 * T) / (T - C20)

    require(Q(6, 5) ** 2 < 2 * C20 * (Q(6, 5) + 1) and reps(Q(6, 5)) < 6
            and reps(Q(3)) < 6, "one anchor: bound for A")
    middle = min(B - v * n0 - (p1 - v) * min(Q(q), reps(Q(12 + i, 20)))
                 - (a0 - v) * Q(13 + i, 20) for i in range(12))
    out = {"centreless mass at most 3/5": small,
           "centreless mass 3/5 to 6/5": middle,
           "centreless mass 6/5 to 3":
               B - v * n0 - (p1 - v) * 6 - (a0 - v) * 3}
    require(Q(2, q) <= b <= 1 and 9 * 2 * b > 1, "one anchor: b")
    unit = Q(0)
    for j in range(1, q + 1):
        for m in range(1, j + 2):
            if (m, j) != (1, 1):
                L = 1 + (j + 2) * b + (1 - m) * (1 - b)
                unit = max(unit, L - 2 * root_down(2 * b * j))
    require(1 + 3 * b - 2 * root_down(2 * b) <= Q(q - 2, 2),
            "one anchor: users")
    out["score of a representative"] = 3 * b - Q(2, 3)
    out["final sum"] = 3 * ((q - 2) * b - 1) - 1 - (2 * q + 2) * unit
    return out


# ---------------------------------------------------------------- no anchor

def variance_costs(q, t):
    """p1, v and a0 from (G), QLY 21.1."""
    z = t * t
    p1 = v = a0 = Q(0)
    for m in range(q + 2):
        for k in range(q + 2 - m):
            for l in range(q + 2 - m - k):
                if m == 0 and k + l < q or m == 1 and k + l == 0:
                    continue
                low = None
                for e in range(k + 1):
                    C = ((1 - z) * m - 2 - 2 * (t - z)
                         - (z * k - Q(119, 100) * e) / 2)
                    for b in range(k - e + 1):
                        E = (Q(b, 32) + Q(49, 100) * l
                             - (Q(b, 8) - Q(7, 10) * l) ** 2
                             / (q + 1 - Q(b, 2)))
                        bx = m - 1 + k - Q(9 * e, 16) - E
                        G = C + (2 - z / 2) * l
                        if bx > 0:
                            G = max(G, C + root_down(4 * z * bx)
                                    + (Q(14, 10) - z / 2) * l)
                        low = G if low is None else min(low, G)
                if m == 0:
                    a0 = max(a0, -low)
                elif m == 1 and k + l == 1:
                    p1 = max(p1, -low)
                elif m == 1:
                    v = max(v, -low)
                else:
                    require(low >= 0, "no anchor: values >= 0")
    require(p1 > v > 0 and a0 > v, "no anchor: order")
    return p1, v, a0


def row_none(q, t, t2, b):
    p1, v, a0 = variance_costs(q, t)
    B = base(q, q + 1, t)

    def A0(T):
        return (B - 2 * q * v - (a0 - v) * T) / (p1 - v)

    T1 = (B - 2 * q * v - (p1 - v) * (q + 1)) / (a0 - v)
    require(C20 < T1 < 3, "no anchor: T1")
    out = {"centreless mass above 3":
           min((T - C20) * A0(T) - T * T - 2 * T for T in (T1, Q(3)))}
    J = (q - 1) // 4                      # 4 (J + 1) >= q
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
    out["no representative"] = B - 2 * q * V0 - 2 * (J + 1) * (F0 - V0)
    out["some representative"] = min(
        B - (V0 * (2 * q - T) + (P0 - V0) * d + F0 * T - c * d * (T - 2))
        for T in (3, 2 * q) for d in (1, q + 1))
    return out


# --------------------------------------------------------------------- rows

TAU = {
    20: [796, 792, 792, 786, 774, 770, 730, 728, 722, 708, 692, 690, 676, 680,
         670, 664, 656, 646, 672, 670, 630, 670],
    21: [796, 772, 772, 778, 768, 748, 726, 715, 709, 698, 684, 670, 666, 656,
         654, 656, 650, 640, 632, 659, 659, 646, 650],
}
SCORE_B = Q(240, 1000)                      # b for one anchor
LAST = {20: (Q(600, 1000), Q(215, 1000)),   # second tau and b for no anchor
        21: (Q(570, 1000), Q(205, 1000))}


def run_row(q, f):
    t = Q(TAU[q][f], 1000)
    if f <= 3:
        return (row0, row1, row2, row3)[f](q, t)
    if f <= q - 3:
        return row_middle(q, f, t)
    if f <= q - 1:
        return row_few(q, f, t)
    if f == q:
        return row_one(q, t, SCORE_B)
    return row_none(q, t, *LAST[q])


def down(x):
    """x rounded down to four decimals."""
    n = (x * 10 ** 4).__floor__()
    sign = "-" if n < 0 else ""
    return "%s%d.%04d" % (sign, abs(n) // 10 ** 4, abs(n) % 10 ** 4)


def run(q):
    good, done = True, {}
    print("%d colours, q = %d" % (q + 1, q))
    for f in range(q + 2):
        if f >= len(TAU[q]):
            print("f=%d MISSING ROW" % f)
            good = False
            continue
        try:
            tests = run_row(q, f)
        except Failure as err:
            print("f=%d FAILED SIDE CONDITION %s" % (f, err))
            good = False
            continue
        label = min(tests, key=tests.get)
        done[f] = tests[label]
        ok = done[f] > 0
        good = good and ok
        print("f=%d r=%d 1000tau=%d margin=%s %s (%s)"
              % (f, q + 1 - f, TAU[q][f], down(done[f]),
                 "closed" if ok else "OPEN", label))
        for name, x in tests.items():
            print("    %-34s %s" % (name, down(x)), flush=True)
    if good and sorted(done) == list(range(q + 2)):
        print("%d colours: all %d rows closed, smallest margin %s"
              % (q + 1, len(done), down(min(done.values()))))
        return True
    print("%d colours: NOT ALL ROWS CLOSED" % (q + 1))
    return False


def main(argv):
    if len(argv) > 1 or argv and argv[0] not in ("21", "22"):
        print("usage: cycles_twenty_one_colours.py [21|22]")
        return 2
    cases = [int(argv[0]) - 1] if argv else [20, 21]
    results = [run(q) for q in cases]
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
