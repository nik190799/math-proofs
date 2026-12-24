#!/usr/bin/env python3
"""Checks for the page proof-cycles-one-even.md (standard library only).

    python3 cycles_one_even.py            run all checks (exit 0 if all pass)
    python3 cycles_one_even.py --fault X  plant fault X; the run must fail (exit 1)
    python3 cycles_one_even.py --faults   plant every fault in turn; exit 0 only if
                                          each one is caught by the check it aims at

The program tests numbers and small cases. It is not part of the proof.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

FAULT = None
FAULTS = {  # fault -> check that has to catch it
    'linear': 'compression', 'bound': 'random',
    'steps': 'growth',
    'detour': 'lengths', 'clique': 'lower', 'cover': 'lower', 'small': 'small',
}


class Failure(Exception):
    pass


def need(ok, text):
    if not ok:
        raise Failure(text)


# ---------------------------------------------------------------- Lemma 5
def compression():
    """min over the allowed y of t = 2(2^w-D)-(w+3-2D)y+y^2, exactly."""
    add = 4 if FAULT == 'linear' else 3
    zeros, n = [], 0
    for w in range(41):
        # t for D > (w+3)/2 has a coefficient <= 0, checked for one value and in general
        top = min(2 ** w, w + 4)
        for D in range(top + 1):
            if w == 0 and D > 0:
                continue                      # a free word of weight 0 is not in T
            c, const = w + add - 2 * D, 2 * (2 ** w - D)
            need(const >= 0, 'constant term')
            n += 1
            if w == 0:                        # 0 < y < 1: decreasing up to y = c/2 >= 1
                need(Fr(c, 2) >= 1 and const - c + 1 >= 0, 'w=0')
                continue                      # t > value at y = 1, so t > 0
            if c <= 0:
                continue                      # t >= y^2 > 0
            y = Fr(c, 2)
            t = const - c * y + y * y
            need(t >= 0, 't<0 at w=%d D=%d: %s' % (w, D, t))
            if t == 0:
                zeros.append((w, D, y))
    need(zeros == [(1, 0, Fr(2))], 'cases of equality: %s' % zeros)
    return '%d pairs (w,D), equality only for an edge with y=2' % n


def words(r):
    W = list(itertools.product((0, 1, 2), repeat=r))
    sim = [[j for j, t in enumerate(W) if all(a == b or 2 in (a, b) for a, b in zip(s, t))]
           for s in W]
    return W, [t.count(2) for t in W], sim


def random_vectors():
    """H(x) <= 2^(r+1) for random capped x, also after greedy improvement."""
    rnd, worst = random.Random(7), {}
    for r in (1, 2, 3):
        W, w, sim = words(r)
        top = 2 ** (r + 1) - (Fr(1, 2) if FAULT == 'bound' else 0)
        best = -9.0
        for trial in range(400 if r < 3 else 150):
            x = [rnd.random() * (1 if k == 0 else k + 1) * (rnd.random() < .4) for k in w]
            for sweep in range(12):           # coordinate ascent: best value of each x_j
                for j in rnd.sample(range(len(W)), len(W)):
                    rest = sum(x[i] for i in sim[j]) - x[j]
                    x[j] = max(0.0, (w[j] + 3 - 2 * rest) / 2)
                    if w[j] == 0:
                        x[j] = min(1.0, x[j])
                h = sum((w[j] + 3) * x[j] - x[j] * sum(x[i] for i in sim[j])
                        for j in range(len(W)))
                best = max(best, h)
                need(h <= top + 1e-9, 'H = %f > %s for r=%d' % (h, top, r))
        worst[r] = round(best, 6)
    return 'largest H found: %s' % worst


# ---------------------------------------------------------------- Lemma 6(a)
# ---------------------------------------------------------------- Lemma 2
def growth():
    """step count and side constants of Lemma 2, for 1/rho from 250 to 10^12"""
    n = 0
    vals = [250 + i for i in range(3000)] + [250 * 1.05 ** i for i in range(450)]
    for inv in vals:
        rho, L = 1 / inv, math.log(inv)
        s = math.floor(5 * L / rho)
        x = 5 * rho / 12 / (1.2 if FAULT == 'steps' else 1)
        al = math.ceil(math.log(1 / (3.44 * rho)) / math.log1p(x))
        be = math.ceil(math.log(3 / (2 * rho)) / x)
        need(2 + al + be <= 4.8 * L / rho + L / 2 + 3.4 - 1.8 / rho + 1e-6, 'step bound')
        need(4.8 * L / rho + L / 2 + 3.4 - 1.8 / rho <= 5 * L / rho - 1 < s, 'below s')
        p = s + s % 2
        need(p % 2 == 0 and s <= p <= s + 1, 'parity')
        need((p - 1) * (4 / rho ** 2) * math.log(p) > 1e9, 'size of h')
        need(0.99 * rho - rho / 3 >= 0.65 * rho >= rho ** 2 / 4, 'last step')
        n += 1
    need(0.998 - 0.25 >= 0.74 and 2 * math.sqrt(0.74) >= 1.72 and 4 * 1.72 >= 6, 'start')
    need(math.log(3.44) > 1.2 and math.log(1.5) < 0.41, 'logarithms')
    return '%d values of rho' % n


# ---------------------------------------------------------------- Lemma 7
# ---------------------------------------------------------------- Section 6
def lengths():
    """length of the odd cycle in (E3)"""
    cnt = 0
    for r in range(1, 8):
        for q in range(1, 2 ** (r - 1) + 1):
            for l in range(3 * 2 ** (r - 1), 3 * 2 ** (r - 1) + 9):
                d = 2 * l + 2 - 6 * q + (1 if FAULT == 'detour' else 0)
                need(d % 2 == 0 and d >= 2, 'detour d=%d' % d)
                need(2 + (2 * q - 1) + 2 * (2 * q - 1) + d == 2 * l + 1, 'length')
                need(d // 2 + 1 <= l, 'points on one side')
                need(1 + 4 * q + (2 * q - 1) <= 3 * 2 ** r + 1, 'other points')
                cnt += 1
    return '%d triples' % cnt


# ---------------------------------------------------------------- constructions
def has_cycle(adj, q):
    """does the graph (list of neighbour bit masks) contain a cycle with q edges?"""
    def go(v, used, left, start):
        cand = adj[v] & ~used
        if left == 0:
            return bool(adj[v] >> start & 1)
        while cand:
            b = cand & -cand
            cand ^= b
            if go(b.bit_length() - 1, used | b, left - 1, start):
                return True
        return False
    full = (1 << len(adj)) - 1
    for s in range(len(adj)):                  # s = smallest point of the cycle
        if go(s, (1 << (s + 1)) - 1, q - 1, s):
            return True
    return False


def double(col, i):
    N = len(col)
    return [[col[a % N][b % N] if a // N == b // N else i for b in range(2 * N)]
            for a in range(2 * N)]


def good(col, n, ls):
    """no C_2n in colour 0, no C_(2l_i+1) in colour i"""
    N = len(col)
    for c, q in [(0, 2 * n)] + [(i + 1, 2 * l + 1) for i, l in enumerate(ls)]:
        adj = [sum(1 << b for b in range(N) if b != a and col[a][b] == c) for a in range(N)]
        if has_cycle(adj, q):
            return False
    return True


def lower():
    cnt = 0
    for r, ns, lmax in [(1, (2, 3, 4), 4), (2, (2, 3), 2), (3, (2,), 1)]:
        for n in ns:
            for ls in itertools.product(range(1, lmax + 1), repeat=r):
                if max(ls) * n * 2 ** r > 40 and max(ls) > 2:
                    continue
                size = 2 * n - 1 + (FAULT == 'clique')
                col = [[0] * size for _ in range(size)]
                for i in range(1, r + 1):
                    col = double(col, i)
                need(FAULT == 'clique' or len(col) == 2 ** r * (2 * n - 1), 'size')
                need(good(col, n, ls), 'doubling fails: n=%d l=%s' % (n, ls))
                cnt += 1
    riv = 0
    for r, n, ls in [(1, 2, (2,)), (1, 2, (3,)), (1, 2, (4,)), (1, 3, (3,)), (1, 3, (4,)),
                     (1, 4, (3,)), (2, 2, (2, 1)), (2, 2, (3, 1)), (2, 2, (3, 2)),
                     (2, 3, (2, 2)), (3, 2, (2, 1, 1))]:
        l, B = ls[0], n - 1 + (FAULT == 'cover')
        size = 2 * l + B
        col = [[1 if max(a, b) < 2 * l else 0 for b in range(size)] for a in range(size)]
        for i in range(2, r + 1):
            col = double(col, i)
        need(good(col, n, ls), 'second construction fails: n=%d l=%s' % (n, ls))
        riv += 1
    for n in range(2, 200):                    # when does it beat the formula?
        for l in range(1, 400):
            need((2 * l + n - 1 > 2 * (2 * n - 1)) == (2 * l >= 3 * n), 'comparison')
    # K_5 as two C_5, points replaced by blue K_(2n-1)
    for n in (2, 3):
        s = 2 * n - 1
        col = [[0 if a // s == b // s else 1 if (a // s - b // s) % 5 in (1, 4) else 2
                for b in range(5 * s)] for a in range(5 * s)]
        need(good(col, n, (1, 1)) and 5 * s > 4 * s, 'K_5 example')
    return '%d + %d colourings without the forbidden cycles' % (cnt, riv)


def small():
    """complete search: R(C_4, C_3) = 7 = 2(2*2-1)+1, and = max(4n-1, 2l+n) at n=2, l=1"""
    def exists(N):
        E = [(a, b) for b in range(N) for a in range(b)]
        blue, red = [0] * N, [0] * N

        def rec(k):
            if k == len(E):
                return True
            a, b = E[k]
            if not red[a] & red[b]:                      # red: no triangle
                red[a] |= 1 << b; red[b] |= 1 << a
                if rec(k + 1):
                    return True
                red[a] ^= 1 << b; red[b] ^= 1 << a
            # blue: no C_4 through ab, that is no blue path a-x-y-b
            ok = not any(blue[a] >> x & 1 and blue[x] & blue[b] & ~(1 << a)
                         for x in range(N) if x != b)
            if ok:
                blue[a] |= 1 << b; blue[b] |= 1 << a
                if rec(k + 1):
                    return True
                blue[a] ^= 1 << b; blue[b] ^= 1 << a
            return False
        return rec(0)
    value = 2 * (2 * 2 - 1) + 1 - (FAULT == 'small')
    need(exists(value - 1) and not exists(value), 'R(C_4,C_3) is not %d' % value)
    return 'R(C_4,C_3) = 7'


CHECKS = [('compression', compression), ('random', random_vectors),
          ('growth', growth), 
          ('lengths', lengths), ('lower', lower), ('small', small)]


def run(quiet=False):
    bad = []
    for name, f in CHECKS:
        try:
            msg, ok = f(), True
        except Failure as e:
            msg, ok = str(e), False
            bad.append(name)
        if not quiet:
            print('%-12s %s  %s' % (name, 'ok  ' if ok else 'FAIL', msg), flush=True)
    return bad


def main(argv):
    global FAULT
    if argv[:1] == ['--faults']:
        missed = 0
        for FAULT, target in FAULTS.items():
            name, f = next(c for c in CHECKS if c[0] == target)
            try:
                f()
                caught = False
            except Failure as e:
                caught, why = True, str(e)
            print('%-9s -> %-12s %s' % (FAULT, target, 'caught: ' + why if caught else 'MISSED'))
            missed += not caught
        return 1 if missed else 0
    if argv[:1] == ['--fault']:
        if len(argv) != 2 or argv[1] not in FAULTS:
            print('faults:', ' '.join(FAULTS))
            return 2
        FAULT = argv[1]
    elif argv:
        print(__doc__)
        return 2
    bad = run()
    print('all checks passed' if not bad else 'FAILED: ' + ', '.join(bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
