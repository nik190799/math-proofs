#!/usr/bin/env python3
"""Exact arithmetic for the case of twenty colours (q = 19).

The proof is in ../proof-cycles-twenty-colours.md; "the text" is that page.
Run from the top folder of the repository:
    python3 erdos-555/code/cycles_twenty_colours.py

For every number f = 0, ..., 20 of free colours the program recomputes the
local costs of an atom, runs the tests named in the text and prints the
margin of each test.  Everything is a fraction; square roots are replaced by
rational bounds on the unfavourable side.  Printed margins are rounded down.
The exit status is 0 only if all 21 rows are present, every side condition
holds and every margin is positive.  Standard library only.
"""
import sys
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import isqrt

q = 19
SCALE = 10 ** 9
SQRT2_UP = Q(1414214, 10 ** 6)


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


def base(f, t):
    """The constant B(q, f)."""
    return (1 + 2 * (t - t * t)) * (f - 1) - q * (1 - t) ** 2


def saving_max(a, t):
    """M(a) = max of a x - ((x - t)_+)^2 over 0 <= x <= 1."""
    if a <= 0:
        return Q(0)
    x = min(Q(1), t + a / 2)
    return a * x - pos(x - t) ** 2


# ------------------------------------------------ costs from Proposition 22.1

def phi_low(b, H, z):
    """Lower bound for the minimum of v + z b / v over v >= H, v > 0."""
    if b <= 0:
        return H
    if H * H <= z * b:
        return root_down(4 * z * b)
    return H + z * b / H


class Refined:
    """Uncapped lower bounds for G over all index choices, for one tau."""

    def __init__(self, f, t, extra=False):
        z = t * t
        self.f, self.t, self.z = f, t, z
        cost, cost_i, cost_pure = {}, {}, {}
        low = {}
        for m in range(1, q + 2):
            for k in range(q + 2 - m):
                H = pos(Q(2 * k + 1 - q - f + m, 2))
                for l in range(q + 2 - m - k):
                    for e in range(k + 1):
                        var = [Q(b, 32) + Q(l, 2)
                               - (Q(b, 8) - Q(l, 2)) ** 2 / Q(q + 1, 2)
                               for b in range(k - e + 1)]
                        C = (1 - z) * m - 2 - 2 * (t - z) - z * k / 2 + e

                        def g(E):
                            return (C + (2 - z) * l
                                    + phi_low(m - 1 + k - Q(9 * e, 16) - E, H, z))

                        G = g(max(var))
                        key = (m, k + l > 0)
                        low[key] = min(low.get(key, G), G)
                        if m > 1 or k + l == 0:   # (1, 0): users only
                            continue
                        j = k + l
                        cost[j] = max(cost.get(j, -G), -G)
                        if extra:
                            G1 = G
                            if j <= 2 and l == 0 and e == 0:
                                G1 = g(min(max(var), Q(1, 160) + Q(j - 1, 32)))
                            cost_i[j] = max(cost_i.get(j, -G1), -G1)
                            if k - e >= 1:
                                G2 = g(max(var[:-1]))
                                cost_pure[j] = max(cost_pure.get(j, -G2), -G2)
        self.low = low
        self.psi = {j: pos(c) for j, c in cost.items()}
        self.p1 = self.psi[1]
        self.v = max(self.psi[j] for j in range(2, q + 1))
        self.w = max(self.psi[j] for j in range(3, q + 1))
        self.h = min([Q(1)] + [g for (m, _), g in low.items() if m >= 3])
        self.gamma = min(self.h, low[(2, True)])
        if extra:
            self.p0 = pos(cost_i[1])
            self.v0 = max(pos(cost_i[j]) for j in range(2, q + 1))
            self.psi_pure = cost_pure
        self.B = base(f, t)
        self.n0 = q + f - 1
        self.kappa = 2 * q - 8 - Q(q + f + 1, 2)

    def side_conditions(self):
        name = "f=%d: " % self.f
        require(0 < self.t < 1, name + "tau")
        require(all(g >= -2 for g in self.low.values()), name + "G >= -2")
        require((1, False) in self.low, name + "anchor label only")
        require(min(self.low[(2, False)], self.low[(2, True)]) >= 0,
                name + "G >= 0 for two centres")
        require(self.p1 >= self.v > 0, name + "p1 >= v > 0")
        require(self.h > 0 and self.kappa > max(self.h, self.v), name + "kappa")
        if self.f > 0:
            require(self.gamma > 0, name + "gamma > 0")
        if self.f >= 3:
            require(self.h > self.v, name + "h > v")
            require(self.v * (q - 1) + self.p1 * self.f - self.B
                    < self.kappa - self.v, name + "delta + xi < 1")

    # payments of the double-centre lemma
    def payments(self):
        out = []
        for i in range(1, 41):
            x = 1 - (1 - self.t) * Q(i, 40)            # x = sqrt(1 - p)
            p = 1 - x * x
            beta = p - 2 * self.t + 2 * self.t * x
            net = Q(1)
            for (m, other), g in self.low_types():
                net = min(net, g - m * p / 2)
            out.append((p, beta, net))
        return out

    def low_types(self):
        return [(k, g) for k, g in self.low.items()
                if k[0] >= 2 and k != (2, False)]

    # prices of one free colour, by number of groups
    def prices(self):
        f, r, psi, t = self.f, q + 1 - self.f, self.psi, self.t
        p1, v, w = self.p1, self.v, self.w
        L = min(q - 1, 1 + (2 * q - 1) // r)
        active, inactive = {1: p1}, {1: v}
        for g in range(2, L + 1):
            for js in index_lists(g, f, r):
                costs = sorted((psi[j] for j in js if j > 1), reverse=True)
                if js[0] > 1:
                    k = min(g, max(2, 2 * q - (g - 1) * r))
                    c = sum(costs[:k])
                    inactive[g] = max(inactive.get(g, Q(0)), c)
                    continue
                c1, c2 = (costs + [Q(0)])[:2]
                c = v + c1 + c2 + saving_max(p1 - v - c2, t)
                b0 = min(js[1], f - 1)
                if b0 >= 2 and g == 2:
                    c = max(c, p1 + max(w, (v * t * SQRT2_UP + v * v / 4) / 2))
                if b0 >= 2 and g >= 3 and js[1] >= 3:
                    c = max(c, v + c1 + c2, p1 + c1 + (1 - Q(1, b0)) * c2)
                active[g] = max(active.get(g, Q(0)), c)
        return L, active, inactive


def index_lists(g, f, r):
    """Nondecreasing index lists allowed by conditions (a)-(d); index 1 at most once."""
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


# ---------------------------------------------------------------- rows

def row_f0(t):
    R = Refined(0, t)
    R.side_conditions()
    return {"all atoms have three centres": R.B + R.h * (q - 1)}


def row_f1(t):
    R = Refined(1, t)
    R.side_conditions()
    return {"ordinary atoms present": R.B + R.gamma * (q - 1) - R.p1,
            "no ordinary atom": R.B + R.h}


def row_f2(t):
    R = Refined(2, t, True)
    R.side_conditions()
    B, g, p1, v, p0, v0 = R.B, R.gamma, R.p1, R.v, R.p0, R.v0
    require(all(c > -Q(11, 4) for c in R.psi_pure.values()),
            "f=2: exceptional blocks")
    pay = R.payments()
    unit = max(min(beta, net) for _, beta, net in pay)
    best = None
    for _, beta, net in pay:
        m = min(beta, net)
        if m <= 0:
            continue
        for x in {Q(0), net - m}:
            W = max([Q(0)] + [R.psi_pure[j] + m + x * Q(3 - j, 2)
                              for j in range(2, q + 1)])
            c = (B + 17 * m + 2 * x - 2 * W
                 - saving_max(R.psi_pure[1] + m + x - W, t))
            best = c if best is None else max(best, c)
    require(best is not None, "f=2: no payment")
    return {"no ordinary atom": B,
            "both colours represented": B + g * (q - 3) - 2 * (p1 + v),
            "one colour, one group": B + g - p1,
            "common centre block, D0 <= 9": B + 9 * g - p1 - v,
            "common centre block, D0 > 9":
                B + 15 * unit - 2 * v0 - saving_max(p0 - v0, t),
            "common pure block, residual": B - R.z * max(R.psi.values()),
            "common pure block, selected": best}


def row_f3(t):
    R = Refined(3, t, True)
    R.side_conditions()
    B, g, p1, v, p0, v0 = R.B, R.gamma, R.p1, R.v, R.p0, R.v0
    L, act, ina = R.prices()
    P, U = max(act.values()), max(ina.values())
    unit = max(min(beta, net) for _, beta, net in R.payments())
    return {"all colours represented":
                B + g * pos(Q(R.n0 - 3 * L - 3)) - 3 * max(P, U),
            "two empty colours": B - max(P, U),
            "one empty, one inactive": B - max(P, U) - U,
            "one empty, one without outside atoms": B - P - p1,
            "one empty, a directed edge": B - p1 - 3 * v - pos(p1 - 2 * v),
            "one empty, no edge, D0 <= 11": B + g * (R.n0 - 2 * L - 11) - 2 * P,
            "one empty, no edge, D0 > 11":
                B + 8 * unit - 2 * (v + v0 + saving_max(p0 - v, t))}


def row_f4(t):
    R = Refined(4, t)
    R.side_conditions()
    B, g = R.B, R.gamma
    L, act, ina = R.prices()
    require(L == 3, "f=4: at most three groups")
    P, U = max(act.values()), max(ina.values())
    unit = max(min(beta, net) for _, beta, net in R.payments())
    return {"all colours active": B - 4 * R.p1 - R.v * max(9 - q, 0),
            "all represented, one or more inactive":
                B + g * pos(Q(R.n0 - 4 * L - 6)) - 3 * max(P, U) - U,
            "two or more empty colours": B - 2 * max(P, U),
            "one empty, the others not all multiple":
                B - 2 * max(P, U) - max(U, R.p1),
            "one empty, three multiple": B + 4 * unit - 3 * P}


def pairs(n):
    return n * (n - 1) // 2


def row_middle(f, t):
    """5 <= f <= 16."""
    R = Refined(f, t)
    R.side_conditions()
    require((1 + t) ** 2 >= 2, "f=%d: tau >= sqrt2 - 1" % f)
    B, p1, v, n0 = R.B, R.p1, R.v, R.n0
    L, act, ina = R.prices()
    P, U = max(act.values()), max(ina.values())
    out = {"all active": B - f * p1 - v * max(2 * f - q + 1, f - 4),
           "an empty colour": B - (f - 1) * max(P, U)}
    lam = [R.gamma * Q(a, 8) for a in range(9)]

    def JA(x):
        return max(c + x * g for g, c in act.items())

    def JI(x):
        return max(c + x * g for g, c in ina.items())

    for d in range(f):
        s = f - d
        total = B - d * P - s * U
        if total > 0:
            out["d=%d, total" % d] = total
            continue
        best3 = max(B + x * (n0 - pairs(s)) - d * JA(x) - s * JI(x)
                    for x in lam)
        parts = [best3]
        if d >= 1:
            pair = p1 + 2 * v - min(p1 - v, v / (f - 2))
            parts.append(max(
                B + x * (n0 - pairs(f) + pairs(d)) - (d - 1) * JA(x)
                - (s - 1) * JI(x) - pair - 2 * L * x for x in lam))
        if d >= 2:
            pair = 2 * v + 2 * saving_max(p1 - v, t)
            parts.append(max(
                B + x * (n0 - pairs(f)) - (d - 2) * JA(x) - s * JI(x)
                - pair - 2 * L * x for x in lam))
        out["d=%d, joint" % d] = min(parts)
    return out


def row_f17(t):
    R = Refined(17, t)
    R.side_conditions()
    B, p1, v, psi = R.B, R.p1, R.v, R.psi
    mid = max(psi[j] for j in range(3, 18))
    lam = 19 * v + 16 * p1 - B
    require(Q(4544, 10 ** 4) < v <= Q(45445, 10 ** 5)
            and Q(7812, 10 ** 4) < p1 <= Q(78127, 10 ** 5)
            and mid <= Q(2955, 10 ** 4) and psi[18] <= Q(3687, 10 ** 4)
            and lam < Q(117, 1000), "f=17: displayed bounds")
    bad, l18 = v - mid, v - psi[18]
    k = R.kappa - v
    require(bad > 0 and l18 > 0 and k > 0 and lam > 0, "f=17: losses")
    return {"d <= 15, count": B - 35 * v - 15 * (p1 - v),
            "d = 16, three blocks":
                1 - lam * max(1 / bad, 1 / (p1 - v), 1 / k),
            "d = 16, final count":
                Q(13, 3) - lam * max(2 / bad, 1 / l18,
                                     Q(4, 3) / (p1 - v), 3 / k),
            "d = 17, all active": B - 17 * p1 - 16 * v}


# ------------------------------------------------ costs from Proposition 21.1

def variance_costs(t, hs=Q(119, 100), sg=Q(3, 10)):
    z = t * t
    p1 = v = a0 = Q(0)
    for m in range(q + 2):
        for k in range(q + 2 - m):
            for l in range(q + 2 - m - k):
                if m == 0 and k + l < q - 1:
                    continue
                low = None
                for e in range(k + 1):
                    C = ((1 - z) * m - 2 - 2 * (t - z)
                         - (z * k - hs * e) / 2)
                    for b in range(k - e + 1):
                        E = (Q(b, 32) + (1 - sg) ** 2 * l
                             - (Q(b, 8) - (1 - sg) * l) ** 2
                             / (q + 1 - Q(b, 2)))
                        bx = m - 1 + k - Q(9 * e, 16) - E
                        G = C + (2 - z / 2) * l
                        if bx > 0:
                            G = max(G, C + root_down(4 * z * bx)
                                    + (2 - z / 2 - 2 * sg) * l)
                        low = G if low is None else min(low, G)
                require(low >= -2, "variance costs: G >= -2")
                if m == 0 and k + l >= q:    # one leaf role, or none
                    a0 = max(a0, -low)
                elif m == 1 and k + l == 1:
                    p1 = max(p1, -low)
                elif m == 1 and k + l > 1:
                    v = max(v, -low)
                elif m >= 2:
                    require(low >= 0, "variance costs: G >= 0")
    require(p1 > v and a0 > v, "variance costs: order")
    return p1, v, a0


def centreless_step(r, t, costs):
    """T <= 3 is impossible: concave function at the ends of [T1, 3]."""
    p1, v, a0 = costs
    f, c = q + 1 - r, Q(344, 1000)
    require((6 - c) ** 2 <= 32, "c >= 6 - 4 sqrt2")
    B = base(f, t)

    def A(T):
        return (B - v * (2 * q - r) - (a0 - v) * T) / (p1 - v)

    T1 = (A(Q(0)) - f) * (p1 - v) / (a0 - v)
    require(c < T1 < 3, "r=%d: T1 in (c, 3)" % r)
    return min((T - c) * A(T) - T * T - 2 * T for T in (T1, Q(3)))


def row_f18(t):
    p1, v, _ = variance_costs(t)
    return {"mass count": base(18, t) - (q - 1) * (p1 + v)}


def row_f19(t, b):
    out = {"centreless mass above 3": centreless_step(1, t, variance_costs(t))}
    require(b >= Q(2, q), "f=19: b >= 2/q")
    failing = set()
    for j in range(1, q + 1):
        for m in range(1, j + 2):
            s = 1 + (j + 2) * b + (1 - m) * (1 - b)
            if s > 0 and s * s > 8 * b * j:
                failing.add((m, j))
    require(failing == {(1, 1), (1, 19)}, "f=19: score list")
    third = Q(1, 3)
    require(third ** 2 < 2 * b, "f=19: monotone score")
    out["score of a representative"] = -(1 + 3 * b - third - 2 * b / third)
    unit = 1 + 21 * b - 2 * root_down(2 * b * 19)
    out["final sum"] = -(1 + 3 * (1 - (q - 2) * b) + 19 * unit)
    return out


def row_f20(t, t2, b):
    out = {"centreless mass above 3": centreless_step(0, t, variance_costs(t))}
    gaps = [Q(4 * max(0, (q - 2 - j) // 2), q) - 3 + 4 * root_down(Q(j, q))
            for j in range(5, q + 1)]
    require(4 * 5 > q, "f=20: 4j > q")
    out["an atom with at most five positive roles"] = min(gaps)
    z = t2 * t2
    require(2 * (2 * t2 * (root_up(2) - 1) - 1 + z / 4) <= b <= 1
            and b >= Q(2, q), "f=20: condition on b")

    def Psi(m, k):
        return (2 + 2 * (t2 - z) - (1 - z) * m + z * k / 2
                - 2 * t2 * root_down(max(0, m - 1 + k)))

    def value(m, j):
        s = 1 + (j + 2) * b + (1 - m) * (1 - b)
        return Psi(m, j + 1 - m) + s / 2 - root_down(2 * b * j)

    P0 = value(1, 1)
    V0 = max(value(m, j) for j in range(1, q + 1)
             for m in range(1, j + 2) if (m, j) != (1, 1))
    W0 = Psi(0, q) + (1 - (q - 2) * b) / 2
    F0 = Psi(0, q + 1) + b / 2
    require(P0 >= V0 >= W0 and F0 >= V0 > 0, "f=20: order")
    B = base(20, t2)
    c = min(F0 - W0, Q(q - 3, 4))
    out["no representative"] = B - 2 * q * V0 - 10 * (F0 - V0)
    out["some representative"] = min(
        B - (V0 * (2 * q - T) + (P0 - V0) * d + F0 * T - c * d * (T - 2))
        for T in (3, 2 * q) for d in (1, q + 1))
    return out


def mil(n):
    return Q(n, 1000)


ROWS = {
    0: ("812", lambda: row_f0(mil(812))),
    1: ("848", lambda: row_f1(mil(848))),
    2: ("800", lambda: row_f2(mil(800))),
    3: ("800", lambda: row_f3(mil(800))),
    4: ("784", lambda: row_f4(mil(784))),
    5: ("768", lambda: row_middle(5, mil(768))),
    6: ("758", lambda: row_middle(6, mil(758))),
    7: ("728", lambda: row_middle(7, mil(728))),
    8: ("732", lambda: row_middle(8, mil(732))),
    9: ("712", lambda: row_middle(9, mil(712))),
    10: ("696", lambda: row_middle(10, mil(696))),
    11: ("680", lambda: row_middle(11, mil(680))),
    12: ("696", lambda: row_middle(12, mil(696))),
    13: ("686", lambda: row_middle(13, mil(686))),
    14: ("680", lambda: row_middle(14, mil(680))),
    15: ("670", lambda: row_middle(15, mil(670))),
    16: ("666", lambda: row_middle(16, mil(666))),
    17: ("692", lambda: row_f17(mil(692))),
    18: ("690", lambda: row_f18(mil(690))),
    19: ("690", lambda: row_f19(mil(690), Q(1, 4))),
    20: ("690, 605", lambda: row_f20(mil(690), mil(605), mil(211))),
}


def down(x):
    """x rounded down to four decimals."""
    n = (x * 10 ** 4).__floor__()
    sign = "-" if n < 0 else ""
    return "%s%d.%04d" % (sign, abs(n) // 10 ** 4, abs(n) % 10 ** 4)


def main():
    good = True
    done = {}
    for f in range(q + 2):
        if f not in ROWS:
            print("f=%d MISSING ROW" % f)
            good = False
            continue
        name, run = ROWS[f]
        try:
            tests = run()
        except Failure as err:
            print("f=%d FAILED SIDE CONDITION %s" % (f, err))
            good = False
            continue
        margin = min(tests.values())
        done[f] = margin
        ok = margin > 0
        good = good and ok
        print("f=%d r=%d 1000tau=%s margin=%s %s"
              % (f, q + 1 - f, name, down(margin), "closed" if ok else "OPEN"))
        for label, x in tests.items():
            print("    %-46s %s" % (label, down(x)), flush=True)
    if good and sorted(done) == list(range(q + 2)):
        print("all %d rows closed, smallest margin %s"
              % (len(done), down(min(done.values()))))
        return 0
    print("NOT ALL ROWS CLOSED")
    return 1


if __name__ == "__main__":
    sys.exit(main())
