"""Checks the numerical conditions (a)-(f) of Section 4 of proof-quadrilaterals-odd-33.md for odd k = 33,...,81.
Integers only.  Prints PASS or FAIL."""

CASES = [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (4, 0), (4, 1), (4, 2), (6, 0)]
FIRST, LAST = 33, 81
ROW33 = {(2, 0): (5, 5, 9, 5, 6), (2, 1): (5, 6, 9, 6, 11), (2, 2): (5, 8, 9, 8, 16),
         (2, 3): (5, 13, 7, 9, 20), (2, 4): (4, 8, 7, 5, 24), (4, 0): (2, 4, 7, 4, 16),
         (4, 1): (2, 3, 9, 3, 18), (4, 2): (2, 4, 7, 3, 27), (6, 0): (0, 0, 7, 0, 30)}


def parameters(k, b, E):
    """z0, theta, kappa, z1, theta2"""
    if k == 33:
        return ROW33[b, E]
    if k >= 43:
        return 6, (k + 5) // 4, 12, 6, (k + 5) // 4
    if b > 2 or E == 0:
        return 5, 6, 12, 6, 9
    if E <= 2:
        return 5, 7, 11, 7, 11
    if E == 3:
        return 5, 13, 9, 6, 14
    return 5, 22, 7, 5, 23


def conditions(k, b, E, z0, th, kap, z1, th2):
    """Return the set of names of the conditions that fail."""
    s = b + E
    R = s * s - (2 * k + 5) * s - 2 * b + 12 * k + 6
    C = 12 * k + 6 + s * s - 7 * E - (2 * k + 7) * b
    W = k * k - 2 * k - 5 + s - C // 2
    J1 = lambda z, t: 2 * z * (k - 3 - t) - 2 * E - z * (z - 1)
    J2 = lambda y, t: 2 * y * (k - t - E - 4) - y * (y - 1)

    def at_most(t, z):          # (J): forces |Z(t)| <= z
        return J1(z + 1, t) > C or (z >= E and J2(z - E + 1, t) > R)

    # the versions for low vertices only
    J1L = lambda z, t: 2 * z * (k - 2 - t) - 2 * E - z * (z - 1)
    J2L = lambda y, t: 2 * y * (k - t - E - 2) - y * (y - 1)

    def at_most_low(t, z):      # (J_L): forces |Z(t) & L| <= z
        return J1L(z + 1, t) > C or (z >= E and J2L(z - E + 1, t) > R)

    bad = set()
    if not (0 <= z0 <= z1 <= th <= th2 and kap >= 7):
        bad.add("order")
    if not at_most(th, z0):
        bad.add("a")
    if not at_most_low(th2, z1):
        bad.add("b")
    if not W > z0:
        bad.add("c")

    # (d): |Z1| <= th
    K = min((kap - i - 1) * (kap - i - 2) + 4 * i for i in range(E + 1))
    K2 = min((kap - i - 1) * (kap - i - 2) + 2 * i for i in range(E + 1))
    if not all(E + z + (C - max(0, J1(z, th))) // K <= th
               for z in range(z0 + 1) if J1(z, th) <= C) and (
            E + z0 + R // K2 > th):
        bad.add("d")

    # (e): (7), (8) and (8') force min(r + 2, q + r) <= th2
    for q in range(-2, kap - 2):
        for g in range(min(th, k + q) + 1):
            total = k + q - g
            for a1 in range(total + 1):
                rest = total - a1
                # a1 >= a2 >= a3 >= 0, a2 + a3 = rest
                if not any(W <= (k - 1) * min(g, E) + a1 * (k + 2 - a2) + rest * (k + 2 - a1)
                           for a2 in range((rest + 1) // 2, min(a1, rest) + 1)):
                    continue
                for r in range(max(-2, -q), k - a1 + 1):
                    if r + min(2, q) <= th2:
                        continue
                    z = q + r
                    if J1L(z, r + 2) > C or (z > E and J2L(z - E, r + 2) > R):
                        continue            # (8') fails
                    if W <= k * (k - r) + (q + r) * (2 + r):
                        bad.add("e")

    # (f)
    for c in range(3, z0 + 4):
        if not (2 * c < k + 1 and c * (k + 1) < k * k + k + 1
                and (k - 1) * (c * (c - 1) // 2) + k + 1 < k * k + k + 1 - c):
            bad.add("f")
    return bad


def main():
    good = all(not conditions(k, b, E, *parameters(k, b, E))
               for k in range(FIRST, LAST + 1, 2) for b, E in CASES)
    print("PASS" if good else "FAIL")


if __name__ == "__main__":
    main()
