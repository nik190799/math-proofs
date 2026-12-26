"""Exact checks of the numbers in proof-cycles-five-colours.md. Standard library only.

Every check uses fractions; square roots are replaced by rational bounds.
Exit code 0 if all checks pass, 1 at the first check that fails.

    python3 cycles_five_colours.py             run all checks
    python3 cycles_five_colours.py --faults    every planted wrong number must be caught
"""
import itertools
import sys
from fractions import Fraction as F
from math import isqrt


class Failed(Exception):
    pass


count = 0


def need(ok, what):
    global count
    if not ok:
        raise Failed(what)
    count += 1


BIG = 10**30


def lo(x):
    """a rational number r with r <= sqrt(x) < r + 1/BIG"""
    x = F(x)
    return F(isqrt(x.numerator * BIG * BIG // x.denominator), BIG)


def up(x):
    return lo(x) + F(1, BIG)


GOOD = dict(
    mu='4/9', mu2='16/25', gam='0.33006', kap_lo='0.44771', kap_up='0.44772',
    hstar='0.9151', d0='0.3353', zeta='0.11506', lam='0.136', lam1='0.2',
    second='-0.094263', first='-0.0596', host1='-0.1199', phi1='-0.07',
    H16='0.7497', X18='0.28282', extra='0.18', root53='8.292',
    d4='0.345', zeta4='0.135', lam4='0.195', second4='-0.1045', first4='-0.0795', host4='-0.13', X4='0.3249',
    r66='8.3303', r73='8.29', r74='8.3175', q1='0.6952', def4='13/18', B='8.3354', arrows='3')


def identities(mu, f):
    """Each identity is a polynomial identity of degree at most 3 in each variable, so 4 values of each variable suffice."""
    v = [F(0), F(1), F(2), F(3)]
    for H, Q, I in itertools.product(v, v, v):
        G = H + Q + I
        D = 2*G*(1-H) + H*H - Q*Q
        need(H*H + 2*H*Q + 2*H*I + Q*Q == 2*G - D, 'pairs at a label (3.1)')
        need(D == H*(2-H) + Q*(2-2*H-Q) + 2*I*(1-H), '(2)')
        need(2*G*(1-H) + H*H - 4*(1-H)**2 - H == (1-H)*(2*G-4+3*H), '(4)')
        for m in v:
            need(D - ((1-m)*H - m/2*Q) == H*(1+m-H) + Q*(2-2*H-Q) + m/2*Q + 2*I*(1-H), 'label that is not full (5.3)')
            need((1-m)*H - m/2*(2-2*H) + m == H, 'R at a full label (3.2)')
        Qf = 2-2*H
        Gf = H + Qf + I
        need(2*Gf*(1-H) + H*H - Qf*Qf - H == (1-H)*(H+2*I), 'full label (5.3)')
        need(Gf == 2-H+I, 'full label, G (5.3)')
    for H in v:
        need(F(10, 9)*H - F(4, 9) - (1-H)*(4+3*H) == f(H), '(11)')
    t23 = F(2, 3)
    for w, x in itertools.product(v, v):
        need(w/3 + F(4, 9) + w*w == F(5, 3)*w + (w-t23)**2, '(1,1)-type (3.2)')
        need((w-t23)**2 + (x-t23)**2 + 2*w*x == (w+x-t23)**2 + F(4, 9), 'joining two types (4.6)')
        need(F(4, 9) - F(25, 9)*w + 4*w*w == 4*(w-F(1, 4))*(w-F(4, 9)), 'all-half excess, factors')
        need(F(4, 9) - F(24, 9)*w + 4*w*w == 4*(w-F(1, 3))**2, 'all-half excess, square')
        need(F(1, 2) - w + w*w/2 == (1-w)**2/2, '(1,1)-type (6.2)')
        g = w + x
        need(1-g+w*w+x*x-g*g/2 == 1-g+(w-x)**2/2, 'two (1,1)-types (6.2)')
        need(F(4, 9) - F(8, 9)*w + 3*w*w - F(5, 3)*w == F(4, 9) - F(23, 9)*w + 3*w*w, 'one-zero excess (5)')
        for a in range(6):
            for b in range(6):
                need(b*w - F(b, 2)*w*w + F(1, 2) - 2*w + (a+b-1)*w*w - F(a, 4)*w
                     == F(1, 2) + (b-2)*w - F(a, 4)*w + (a-1+F(b, 2))*w*w, 'S(x) (3.3)')
                need((2+F(a, 4))**2 - 2*(F(3*b, 2)+a-1) == 6-3*b-a+F(a*a, 16), 'discriminant (3.3)')
                S = F(1, 2) + (b-2)*w - F(a, 4)*w + (a-1+F(b, 2))*w*w
                need(S - b*w*(1-w) == F(1, 2) - (2+F(a, 4))*w + (F(3*b, 2)+a-1)*w*w, 'type with two hubs (3.3)')
        for a in range(2, 5):
            left = (F(1, 2)-w+w*w) + (F(1, 2)-(1+F(a, 4))*x+a*x*x) - g*g/2
            need(left == 1-g+g*g/2-2*g*x+(1+a)*x*x-F(a, 4)*x, '(1,1)- and (1,a)-type (6.2)')
            S = F(1, 2) - w - F(a, 4)*w + (a-F(1, 2))*w*w
            need(S + w*w/2 == F(1, 2) - (1+F(a, 4))*w + a*w*w, 'phi_a (6.2)')
            for c in range(2, 5):
                need(a*w*w+c*x*x-(a*w+c*x)/4 == a*(w-F(1, 8))**2+c*(x-F(1, 8))**2-F(a+c, 64), 'two types (6.2)')
    for lam, ze, t in itertools.product(v, v, v):
        s = (lam+ze)/2
        need((t-t23)**2+lam*(1-t)-ze*t == (t-t23-s)**2 + (lam-2*ze)/3 - s*s, 'minimum for one weight (4.6)')
        need(2*(t/2-t23)**2+lam*(2-t)-ze*t-ze*(1-t/2) == 2*(t/2-t23)**2+lam*(2-t)-ze-ze*t/2, 'one hosted colour (4.6)')
        need(F(4, 4)-F(8, 3)+F(16, 9)+2*lam-2*ze == F(1, 9)+2*lam-2*ze, 'psi(4) (4.6)')
        for n in (2, 3, 4, 5):
            need(n*(F(2, n)-t23)**2+lam*(n-2)-2*ze == F(4, n)-F(8, 3)+F(4*n, 9)+lam*(n-2)-2*ze, 'psi (4.6)')


def phi(lam, ze):
    """lower bounds (4.6): second colour; first colour; first colour with one hosted colour; with two or more"""
    t23 = F(2, 3)
    s = (lam+ze)/2
    one = (lam-2*ze)/3 - s*s
    psi3 = lam-2*ze
    W = F(4, 3)+lam+ze/2                      # where the derivative vanishes
    need(2*(W/2-t23)-lam-ze/2 == 0, 'place of the minimum (4.6)')
    host = 2*(W/2-t23)**2+lam*(2-W)-ze-ze*W/2
    return min(2*one, psi3), min(one, F(1, 18)-ze), min(host, psi3), F(1, 9)+2*lam-2*ze


def run(c):
    c = {k: F(v) for k, v in c.items()}
    mu, mu2, d0, ze = c['mu'], c['mu2'], c['d0'], c['zeta']

    def f(H):
        return 3*H*H+F(19, 9)*H-F(40, 9)

    identities(mu, f)

    # 3.2
    gam = c['gam']                            # a lower bound for gamma
    g_lo, g_up = F(4, 3)*lo(2)-F(14, 9), F(4, 3)*up(2)-F(14, 9)
    k_lo, k_up = F(7, 3)-F(4, 3)*up(2), F(7, 3)-F(4, 3)*lo(2)
    need(gam < g_lo, 'gamma')
    need(g_lo+k_up == F(7, 9) == g_up+k_lo, 'gamma + kappa')
    need(c['kap_lo'] < k_lo and k_up < c['kap_up'], 'kappa')
    need((1-mu)-mu == F(1, 9) == F(5, 3)-F(14, 9) == F(22, 9)-F(7, 3), 'rate(1,2) in two forms')

    def rate(b, a):                           # a lower bound
        return (1-mu)*b-mu/2*a+2*lo(mu*(a+b-1))
    tiny = F(1, 10**25)                       # rate(1,2) = 5/3+gamma and rate(2,0) = 22/9 are equalities
    need(mu == F(4, 9) and lo(mu) <= F(2, 3) <= up(mu), 'mu')
    need((1-mu) == F(5, 9) and mu/2 == F(2, 9), 'coefficients of the rate')
    need((1-mu)*2+2*F(2, 3) == F(22, 9), 'rate(2,0)')
    for a in (3, 4):
        need(rate(1, a) > F(5, 3)+g_up, '(6), one hub')
    need(abs(rate(1, 2)-F(5, 3)-g_lo) < tiny, '(6), rate(1,2)')
    for b in range(2, 6):
        for a in range(0, 6-b):
            if (b, a) != (2, 0):
                need(rate(b, a) > F(22, 9), '(6), two hubs, 22/9')
            need(rate(b, a) > F(5, 3)+g_up*b, '(6), two hubs, gamma')
            need((2+F(a, 4))**2-2*(F(3*b, 2)+a-1) == 6-3*b-a+F(a*a, 16) <= 0, 'discriminant (3.3)')

    # 4.5
    hs = c['hstar']
    need(f(F(1)) == F(2, 3) and f(hs) < 0, 'f(1) and h*')

    # 4.6
    lam, lam1 = c['lam'], c['lam1']
    sec, fir, ho, two = phi(lam, ze)
    need(sec >= c['second'], 'table, line 1, second colour')
    need(fir >= c['first'], 'table, line 1, first colour')
    need(ho >= c['host1'], 'table, line 1, one hosted colour')
    need(two > 0, 'table, line 1, two hosted colours')
    sec1, fir1, _, _ = phi(lam1, ze)
    need(min(sec1, fir1) >= c['phi1'], 'table, line 2')
    for q in range(2, 6):
        need(F(1, q)-F(4, 3)+F(4*q, 9) >= F(1, 18), 'q types at one label (4.6, 7.5)')

    # 5, before 5.1
    m = 1-d0                                  # bound for H, 0.6647
    need(F(38, 100)**2 < F(4, 27) and m/3 < F(38, 100), 'one-zero excess decreases')
    need(4/(9*(m/3))-F(23, 9)+3*(m/3) >= ze, 'one-zero excess')
    need(F(25, 3) < 8+d0, '25/3')
    need(max(lam, lam1)+ze < gam, 'lambda + zeta < gamma')
    need(2+2*d0 > max(lam, lam1), 'E pays the gaps')

    def E(H, d):
        return (1-H)*(2+2*d+3*H)

    # 5.1
    need(-f(m) > F(4, 9), 'pure colour (5.1)')
    need(2*(ze+F(1, 9)) < F(46, 100) < 2+2*d0-lam1, 'bracket (5.1)')
    need(ze*(6+d0)-F(2, 9)+5*c['phi1'] > 0, 'end of 5.1')

    # 5.2
    H16 = c['H16']
    need(2*hs > 2-d0 and m < hs and 1-hs < F(85, 1000), 'one heavy pure colour (5.2)')
    need(2-d0-hs < H16 and m < H16, '(16)')
    need(-f(H16) > F(2, 3), '(a)')
    need(E(F(0), d0) > F(2, 3) and E(H16, d0) > F(2, 3), '(b)')
    need(6*hs+F(19, 9) > 7 > gam-lam, 'slope of f (d)')
    need(-F(2, 3)+(gam-lam)*(1+d0)+6*ze > c['X18'], '(18)')
    need(2*(F(2, 3)-F(85, 1000))**2-F(17, 100)*ze > 0, 'hosted by c (e)')
    need(all(n*(F(2, 3)-F(17, 100)/n)**2 == F(4*n, 9)-F(68, 100)/3+F(289, 10000)/n for n in range(2, 6)), 'expansion (e)')
    need(F(4, 9) > F(289, 10000)/4, 'monotone in n (e)')
    need(c['X18']+3*min(c['second'], c['first']) > 0, 'first case of (e)')
    need(min(c['first'], c['host1']/2) >= -F(6, 100) and c['X18'] > F(24, 100), 'second case of (e)')

    # 5.3
    need((-8*5*F(1, 25))+2*lo(mu2*4)+tiny >= F(8, 5), 'all-half (5.3)')
    w = F(2216, 10000)
    need(m/3 < w and F(46, 100)**2 < mu2/3, 'one-zero range (5.3)')
    need(-F(32, 25)+mu2/w+3*w > F(8, 5), 'one-zero (5.3)')
    for b in range(1, 6):
        for a in range(0, 6-b):
            if (b, a) in ((1, 0), (1, 1), (2, 0)):
                continue
            need((1-mu2)*b-mu2/2*a+2*lo(mu2*(a+b-1)) >= F(8, 5)+F(9, 25)*b, 'types with a hub (5.3)')
    need((1-mu2) == F(9, 25) and mu2/2 == F(8, 25) and mu2 == F(4, 5)**2, 'coefficients (5.3)')
    need((1-mu2)*2+2*F(4, 5) == F(8, 5)+F(9, 25)*2, '(2,0)-type (5.3)')
    for H in (F(0), m):
        need(mu2-F(31, 25)*H+(1-H)*(4+3*H) >= 1, 'pure colour (5.3)')
    ex = c['extra']
    need(F(9, 25)/2 >= ex, 'label with H >= 1/2 (5.3)')
    need(F(1, 2)+F(9, 25) == F(86, 100), '0.86 (5.3)')
    half = F(1, 2)                            # H < 1/2
    need(min(1+mu2-half, mu2/2, 2*(1-half)) >= F(32, 100), '0.32 (5.3)')
    need(min(1+mu2-half, mu2/2+half, 2*(1-half)) >= F(82, 100), '0.82 (5.3)')
    need(10-F(8, 5) == F(84, 10), 'T <= 8.4')
    need(F(86, 100)*(10-F(84, 10)) >= ex, 'n >= 5')
    need(F(32, 100) >= ex, 'N > 1')
    need(F(82, 100)*d0 >= F(27, 100) >= ex, 'N <= 1')
    root = F(42, 10)+up(F(42, 10)**2-5*ex)
    need(root < c['root53'] < 8+d0, 'root (5.3)')

    # 5.4
    d4, z4, l4 = c['d4'], c['zeta4'], c['lam4']
    w = (1-d4)/3
    need(d4 >= d0, '0.345')
    need(4/(9*w)-F(23, 9)+3*w >= z4, 'one-zero excess (5.4)')
    need(l4+z4 < gam, 'lambda + zeta < gamma (5.4)')
    sec4, fir4, ho4, two4 = phi(l4, z4)
    need(sec4 >= c['second4'] and fir4 >= c['first4'] and ho4 >= c['host4'] and two4 > 0, 'table, line 3')
    need(7 > z4 and -F(2, 3)+z4*(7+d4) > c['X4'], 'budget (5.4)')
    need(2*(F(2, 3)-F(85, 1000))**2-F(17, 100)*z4 > 0, 'hosted by c (5.4)')
    need(c['X4']+3*min(c['second4'], c['first4']) > 0, 'first case (5.4)')
    need(c['host4']/2 >= c['first4'] and c['X4']+4*c['first4'] > 0, 'second case (5.4)')

    # 6
    need(all(F(a, 64) <= F(1, 16) for a in range(5)) and F(1, 2) > F(1, 16), '6.1')
    low = [F(1, 4)]
    for a in (2, 3, 4):
        need((1+F(a, 4))**2-2*(a-F(1, 2)) == 2-F(3*a, 2)+F(a*a, 16) < 0, 'discriminant of S (6.2)')
        low.append(F(1, 2)-(1+F(a, 4))**2/(4*a))
    need(min(low) == F(7, 32) and 3*min(low) == F(21, 32) > F(1, 2), 'three types (6.2)')
    for a, t, val in ((2, F(1, 4), F(5, 64)), (3, F(3, 4), F(7, 256)), (4, F(1), F(1, 20))):
        need(F(1, 2)-(2+t)**2/(4*(1+a)) == val > 0, '(1,1)- and (1,a)-type at g = 1 (6.2)')
    for a in (2, 3, 4):
        for b in range(a, 5):
            q = F(a*b, a+b)
            A2, A1, A0 = q-F(1, 2), -(1+q/2), 1+q/16-F(a+b, 64)
            if (a, b) == (2, 2):
                need((A2, A1, A0) == (F(1, 2), -F(3, 2), 1), 'two (1,2)-types (6.2)')
            else:
                need(A2 > 0 and A1*A1-4*A2*A0 < 0, 'two types with halves (6.2)')
    for s, val in ((F(0), 1), (F(2), 0)):
        g = 1-s/2
        need(g+g*g/2-F(1, 2)+s/4 == val, 'pure colour with hosted colours (6.4)')
    need(max([k+F(5-k, 4) for k in range(3)]+[F(2), F(5, 2), F(11, 4)]) == F(11, 4), '11/4')
    need(4+up(16+F(11, 4)) < c['r66'], 'root (6.6)')

    # 7
    need(F(7, 9) < F(17, 18) and k_up < F(7, 9) and F(22, 9)-F(5, 3) == F(7, 9), 'deficits')
    need(F(17, 9)-F(4, 9) == F(13, 9) and 10-F(22, 9) == F(68, 9), '7.1')

    def bound(C):                             # upper bound for the root of T^2 - (68/9)T - C
        return F(34, 9)+up(F(34, 9)**2+C)
    need(bound(F(26, 9)+F(28, 9)) < c['r73'], 'root (7.3)')
    need(4*k_up < F(14, 9)+k_lo and F(7, 9) < 3*k_lo, 'constants (7.4)')
    need(bound(F(13, 3)+F(14, 9)+k_up) < c['r74'], 'root (7.4)')
    need(k_up < c['def4'], 'q = 0 (7.5)')
    x = F(7, 9)-k_lo                          # maximum of x*t-(t-2/3)^2 is 2x/3+x^2/4
    need(k_up+2*x/3+x*x/4 < c['q1'] < c['def4'], 'q = 1 (7.5)')
    need(F(7, 9)-F(1, 18) <= c['def4'], 'q >= 2 (7.5)')
    C = F(13, 9)*4+c['def4']
    need(F(34, 9)**2+C == F(6730, 324), '6730')
    B = (68+up(6730))/18
    need(B < c['B'] and (68+lo(6730))/18 > F(833536, 100000), 'B')
    need(max(8+d0, c['r66'], c['r73'], c['r74'], F(8)) < (68+lo(6730))/18, '7.7')
    need(B < 8+d4, '7.7 without the four-colour value')

    # 7.6
    pairs = list(itertools.combinations(range(5), 2))
    orders = [[p.index(i) for i in range(5)] for p in itertools.permutations(range(5))]
    worst = 0
    for bits in range(1024):
        arrows = [(i, j) if bits >> n & 1 else (j, i) for n, (i, j) in enumerate(pairs)]
        worst = max(worst, min(sum(o[i] > o[j] for i, j in arrows) for o in orders))
    need(worst <= c['arrows'], 'three arrows (7.6)')


FAULTS = dict(
    mu='1/2', mu2='3/5', gam='0.33007', kap_lo='0.44772', kap_up='0.44771', hstar='0.9152', d0='0.3352',
    zeta='0.1151', lam='0.135', lam1='0.22', second='-0.09426', first='-0.0594', host1='-0.1198', phi1='-0.069',
    H16='0.7495', X18='0.28283', extra='0.19', root53='8.291', d4='0.344', zeta4='0.1351', lam4='0.2',
    second4='-0.1044', first4='-0.0794', host4='-0.12', X4='0.325', r66='8.3301', r73='8.28', r74='8.3174',
    q1='0.6949', def4='0.72', B='8.3353', arrows='2')


def main():
    if sys.argv[1:] == ['--faults']:
        try:
            run(GOOD)
        except Failed as e:
            print('CHECK FAILED without a fault:', e)
            return 1
        missed = []
        for name, value in FAULTS.items():
            try:
                run(dict(GOOD, **{name: value}))
            except Failed as e:
                print('caught  %-8s = %-9s at: %s' % (name, value, e))
            else:
                missed.append(name)
                print('MISSED  %-8s = %s' % (name, value))
        if missed or set(FAULTS) != set(GOOD):
            print('FAULTS NOT CAUGHT:', missed)
            return 1
        print('all %d planted faults were caught' % len(FAULTS))
        return 0
    if sys.argv[1:]:
        print(__doc__)
        return 1
    try:
        run(GOOD)
    except Failed as e:
        print('CHECK FAILED:', e)
        return 1
    print('all %d checks passed' % count)
    return 0


if __name__ == '__main__':
    sys.exit(main())
