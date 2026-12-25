# Common denominator for the zero test of zeros.py (Section 6, "The vanishing at t0"), computed instead of estimated.
# zeros.py shows for every claimed zero v that all values v(k, eps) at the conjugates are below 1e-1800 in absolute value.
# The conclusion v = 0 needs an integer-making factor Den with Den^s * C(s, j) * 1e-1800 * max(1, M)^(s-1) < 1, where s = 2^nroots
# is the number of sign choices (at most 4, so C(s, j) <= 6) and M the largest |v(k, eps)|.
# Here each Taylor coefficient is followed through exactly the operations of zeros.py, not as a number but as a denominator:
# a monomial in the generators 2, 3, 5, the leading coefficients l0 of the divisors and E0 of the radicands. A value with the
# monomial d times prod g^d_g is an algebraic integer. Rules: sums take the maximum exponent, products add exponents; the Taylor
# coefficients of cos and sin of 2 pi (a + b t)/q have the denominator 2 * (power of 2) * n!  (pi is a formal unit); division by a
# series with leading coefficient l0 and the square root of a series with leading coefficient E0 add one power of l0 resp. of 2 E0
# per order. A bound for all conjugates of a generator: 2, 3, 5 themselves; for l0 and E0 the largest absolute value over all
# conjugates (recorded by zeros.py) times the bound of their own denominator.
# Prints the largest log10(6 * Den^s * max(1,M)^(s-1)) over all claims; it must be below 1800. Exit status 1 otherwise.
# usage: zeros_den.py   (reads claims.txt and sides.txt as zeros.py does; runs the full zero test as well)
import sys, math
sys.argv[1:] = ['0', '1', '1']
import zeros as Z

class DS(list):
    """six Taylor coefficients; each is a dict generator -> exponent, or None for a coefficient that is identically 0"""
    symbolic = True
    def __add__(a, b):
        b = dsc(b); return DS(mx(a[i], b[i]) for i in range(6))
    __radd__ = __sub__ = __rsub__ = __add__
    def __mul__(a, b):
        b = dsc(b); o = []
        for n in range(6):
            r = None
            for i in range(n + 1): r = mx(r, pl(a[i], b[n - i]))
            o.append(r)
        return DS(o)
    __rmul__ = __mul__
    def __pow__(a, n):
        assert n == 2; return a * a

def mx(a, b):           # common denominator of two coefficients
    if a is None: return b
    if b is None: return a
    r = dict(a)
    for k, v in b.items(): r[k] = max(v, r.get(k, 0))
    return r

def pl(a, b):           # denominator of a product
    if a is None or b is None: return None
    r = dict(a)
    for k, v in b.items(): r[k] = r.get(k, 0) + v
    return r

def dsc(x):
    if type(x) is DS: return x
    if isinstance(x, int): return DS([{}] + [None] * 5)     # an integer constant
    raise Exception('unexpected scalar')

UNIT = DS([{}] + [None] * 5); HALF = DS([{2: 1}] + [None] * 5)
LH = {}                 # log10 of the bound for all conjugates of a generator l0 / E0

def lh(d):              # log10 of a bound for all conjugates of the monomial d
    return 0.0 if d is None else sum(v * (math.log10(k) if isinstance(k, int) else max(0.0, LH[k])) for k, v in d.items())

class DEmb:
    """the same formulas as zeros.Emb, on denominators"""
    def __init__(S): S.sc = {}; S.c = {}
    def one(S): return UNIT
    def ang(S, f, q, m):
        key = (f, q, m)
        if key not in S.sc:
            b = 2 * Z.F(f[1], q); e = int(math.log2(b.denominator)); assert 2 ** e == b.denominator; o = []
            for n in range(6):
                if (m == 1 and n % 2) or (b == 0 and n): o.append(None); continue
                r = n // 2 if m else n; ff = math.factorial(r); d = {2: 1 + e * r}
                for p in (2, 3, 5):
                    while ff % p == 0: ff //= p; d[p] = d.get(p, 0) + 1
                o.append(d)
            S.sc[key] = (DS(o), DS(o))
        return S.sc[key]
    def sq(S, D, key):  # square root of D = (t - t0)^j * (E0 + ...), j as found by zeros.py at k = 1
        j = Z.REC['j', key]
        for i in range(j): WORST.update(lh(D[i]) + 1, ('radicand', key))
        E = [D[i] for i in range(j, 6)] + [None] * j; g = ('E', key)
        d0 = E[0] if E[0] is not None else {}
        LH[g] = math.log10(Z.HS[g]) + lh(d0); h = [d0]
        for n in range(1, 6):
            r = E[n]
            for i in range(1, n): r = mx(r, pl(h[i], h[n - i]))
            h.append(pl(r, {2: 1, g: 1}))
        return DS(([None] * (j // 2) + h)[:6])
    def node(S, z, m):
        key = (z[0], z[2]) + z[3:] + (m,)
        if key in S.c: return S.c[key]
        ty, sing = z[0], z[2]; f = [(z[i], z[i + 1]) for i in range(3, len(z), 2)]
        if ty == 1:
            mm, a, d = f; c, s = S.ang((2 * a[0] - mm[0], 2 * a[1] - mm[1]), 2, m); r = S.ang(d, 2, m)[1] * 2; D = (r - s) * (r + s)
            if sing in (3, 4): return D
            h = DS([None] * 6) if sing == 9 else S.sq(D, key); cw, sw = S.ang(mm, 2, m); R = ((c * cw, c * sw), (h * cw, h * sw))
        else:
            a, g, u, v, d1, d2 = f; l = S.ang(g, 2, m)[1] * 2; r1 = S.ang(d1, 2, m)[1] * 2; r2 = S.ang(d2, 2, m)[1] * 2; s = r1 + r2
            num = S.ang(v, 4, m)[0] * S.ang(u, 4, m)[1] * 4
            j = Z.REC['l', key]; den = DS(list(l[j:]) + [None] * j); nn = DS(list(num[j:]) + [None] * j); G = ('l', key)
            d0 = den[0] if den[0] is not None else {}; LH[G] = math.log10(Z.HS[G]) + lh(d0); iv = [{G: 1}]
            for n in range(1, 6):    # 1/den as a series
                r = None
                for i in range(1, n + 1): r = mx(r, pl(den[i], iv[n - i]))
                iv.append(pl(r, {G: 1}))
            q = nn * DS(iv); xi = (q * s + l) * HALF; D = (s - l) * (s + l) * ((1 - q) * (1 + q))
            if sing in (3, 4): return D
            Y = (DS([None] * 6) if sing == 9 else S.sq(D, key)) * HALF
            c, sn = S.ang((2 * a[0] + g[0], 2 * a[1] + g[1]), 2, m); ca, sa = S.ang(a, 1, m)
            R = ((ca - xi * sn, sa + xi * c), (-1 * Y * c, -1 * Y * sn))
        S.c[key] = R; return R
    pos = Z.Emb.pos

class Worst:
    def __init__(S): S.v = 0.0; S.what = None; S.over = 0
    def update(S, v, what):
        if v > S.v: S.v, S.what = v, what
        if v >= 1800: S.over += 1
WORST = Worst()

class Hook:
    def new_chart(S, t0, dr, L): S.de = DEmb(); LH.clear()
    def claim(S, f, signs, nroots):
        dn = f(S.de, signs); s = 2 ** nroots; H = max([lh(d) for d in dn] + [0.0])
        WORST.update(s * H + (s - 1) * max(0.0, math.log10(Z.MV[0] + 1e-300)) + math.log10(6), (Z.nm, round(H, 2), s))

Z.HOOK = Hook()
Z.main()
print('largest log10(6 Den^s max(1,M)^(s-1)) over all claims: %.1f (must be < 1800), at' % WORST.v, WORST.what,
      '; claims at or above 1800:', WORST.over)
sys.exit(1 if WORST.over else 0)
