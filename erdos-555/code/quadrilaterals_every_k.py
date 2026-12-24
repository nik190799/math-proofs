#!/usr/bin/env python3
"""Verification of the numerical conditions (C1)-(C12) of the proof (Section 9 of the text,
proof-quadrilaterals-every-k-conditions.md).

A row is (c, k0) with constants alpha, beta, gamma, eps, theta, zeta. With tau = t/k^(3/5) and e = k^(-1/10) put
  q1 = 1/k = e^10,          q2 = k^(-1/2) = e^5,          q3 = t/k = tau e^4,   q4 = t^(3/2)/k = tau^(3/2) e,
  q5 = t^3/k^2 = tau^3 e^2, q6 = t^2/k^(3/2) = tau^2 e^3, q7 = t^5/k^3 = tau^5.
margins() returns the margins of Section 9.4. Each is nonincreasing in tau and in 1/k, so its positivity at the corner
tau = c, k = k0 gives the condition for all k >= k0 and 1 <= t <= c k^(3/5).

Part 1  margins at the corner of each row, exact rational interval arithmetic (this is the part the proof uses)
Part 2  rows with a wrong entry must be rejected
Part 3  the conditions (C1)-(C12) of Section 2 themselves, in interval arithmetic, at sample points (check)
Part 4  the numbers k1 of the table: c k1^(3/5) - sqrt(k1)/3 >= 1 at k1, and < 1 one unit lower in the second digit

Usage: python3 code/quadrilaterals_every_k.py     (standard library only; prints PASS and exits with status 0 if everything holds)
"""
from fractions import Fraction as Fr
from math import isqrt
import sys

SC = 10**30
class I:
    def __init__(s, lo, hi=None):
        s.lo = Fr(lo); s.hi = Fr(hi if hi is not None else lo); assert s.lo <= s.hi
    def __add__(s, o): o = cv(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __sub__(s, o): o = cv(o); return I(s.lo - o.hi, s.hi - o.lo)
    def __rsub__(s, o): return cv(o) - s
    def __neg__(s): return I(-s.hi, -s.lo)
    def __mul__(s, o):
        o = cv(o); q = [s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi]; return I(min(q), max(q))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = cv(o); assert o.lo > 0 or o.hi < 0, "division by interval containing 0"; return s * I(1/o.hi, 1/o.lo)
    def __rtruediv__(s, o): return cv(o) / s
    def __pow__(s, m):
        assert m == 2; return s*s if s.lo >= 0 else I(0, max(s.lo**2, s.hi**2))
def cv(x): return x if isinstance(x, I) else I(x)
def _dn(q): return Fr(isqrt(int(q * SC * SC)), SC)
def isq(x):
    x = cv(x); assert x.lo >= 0
    up = _dn(x.hi); up = up if up*up >= x.hi else up + Fr(1, SC)
    return I(_dn(x.lo), up)
def imax(a, b): a, b = cv(a), cv(b); return I(max(a.lo, b.lo), max(a.hi, b.hi))

def root_enclose(N, m):
    """rational interval containing N^(1/m); N is a positive rational; 200 bisection steps."""
    N = Fr(N); lo, hi = Fr(0), max(Fr(1), N)
    for _ in range(200):
        mid = (lo+hi)/2
        if mid**m <= N: lo = mid
        else: hi = mid
    return I(lo, hi)

def margins(P, q1, q2, q3, q4, q5, q6, q7, sqrt=isq, mx=imax):
    al, be, ga, ep, th, ze = P['alpha'], P['beta'], P['gamma'], P['eps'], P['theta'], P['zeta']
    D1n = 1 - 4*q3 - (1+q1)/2
    D2n = 1 - 4*q3 - 2*q3*(1+q1)*(1+q3)
    mc1 = (1+q1+q1*q1)*(1+3*q1)/D1n
    mc = (1+q1+q1*q1)*(1+3*q1)/D2n                     # M2 <= mc t^2
    mu = (1+q3)*q1 + q3*(1+2*q1)*mc                  # mu1 <= mu t
    n1 = sqrt((1+q1)*(1+3*q1)) + (1+q1)*(1+q3)*q4 + (1+q1)*(1+2*q1)*q4*mc
    bb = q4 + (1+q1) + n1                           # Bbar <= bb t^1.5 k
    bs = mx(1+q1, n1+q4)                            # Bbar <= bs (t+t^1.5) k
    ps = (1+q1) + bb
    lp = (sqrt(1+3*q1) + sqrt(1+q1)*(q4*(1+q3) + q4*(1+2*q1)*mc))**2      # Lam'bar <= lp t^2 k
    xb = 2*q4*ps/(1-ga*q2) + q1 + q6*mc/(ga-q2)
    gk = sqrt(2*(ep*q1 + q4*bb))
    xq = 2 + 4*q3 + 4*q1 + 8*q3*q1
    zm1 = 8*q3*(1+q1) + 16*q3*q3*(1+q1)**2 + 4*q3*xq
    ls = q3*(1+q1+q3*mc)
    W = (2*ls + q3*q3*mc + q3*q3 + q4*sqrt((1+q1+q3*mc)*(1+3*q1))
         + (1+q1+q3*mc)*(q3*q3*(1+q3) + q5*(1+2*q1)*mc))
    kn = ze - q1                                    # kappa >= kn k
    # Lam'' t^3/k^4 <= Lv   (Lam'' = (sqrt Lam + (1+mu1) sqrt T)^2)
    la = sqrt(1+3*q1) + sqrt(1+q1)*(q4*(1+q3) + q4*(1+2*q1)*mc)
    Lv = (la*sqrt(q7) + sqrt(1+q1)*q6)**2
    S6 = 6*q3 + be*(q3+q4)                         # (6t+s1)/k
    A1 = 10*mc/al + 4*mc*S6/(al*al)                # A1 <= A1 t^3/k
    Rk = 2*Lv*A1/(al-2*q3)**2 + sqrt((4*mc*Lv/(al*al))**2 + 8*mc*bb*q4*Lv/(al*al))/(al-2*q3)   # Rbar/k
    A2 = 5*(2*mc + sqrt(2*mc))/kn + 4*mc*S6/(kn*kn)
    Dk = 8*Lv*A2/(kn*kn) + (2/kn)*sqrt((4*mc*Lv/(kn*kn))**2 + 8*mc*bb*q4*Lv/(kn*kn))          # Dbar/k
    w = th - al
    m = {}
    m['C1 k+1-4t>0'] = 1 - 4*q3
    m['C1 A0<=A*'] = Fr(1, 4) - q3*(1+q3)
    m['C1 d1>0'] = D1n
    m['C2'] = Fr(1, 4) - zm1 - q1 - q1*q1
    m['C3 M1<=A0'] = 1 - q3*mc1
    m['C3 d2>0'] = D2n
    m['C4'] = 1 - q1 - 2*q1*q1 - q3*q3*mc - W
    m['C5 D1>=2'] = ga - 2*q2
    m['C5 K-D1>0'] = 1 - ga*q2
    m['C5 (K-D1)^2>=2Psi'] = (1-ga*q2)**2 - 2*q4*ps
    m['C5 4t>mu1'] = 4 - mu
    m["C6 kappa0>2t"] = al - 2*q3
    m["C6 kappa0^2>=2M2(1+t)"] = al*al - 2*mc*(q3*q3 + q5)
    m["C6 E1bar"] = ep - (xb + (1+3*q1)/(16*(1-mu/4)**2) + bs/be + q6*mc/(ga-q2) + Rk)
    m['C7'] = 1 - q1 - ga*q2 - 5*q3 - 3*gk - ep - th
    m['C8 Z0'] = 1 - q4*ps - (1+2*q1)*(ep + gk + q1) - ze
    m['C8 Z0>k+2'] = ze - q1 - 2*q1*q1
    m["C9 d0>2kappa0"] = th - 2*al
    m["C9"] = w*w - (10*(q3*q3+q5) + lp*(q3*q3+q5)/w + 12*q3*q3 + 2*be*(q3*q3+q3*q4) + 10*q5
                      + 2*q5*sqrt((10 + lp/w)*lp/w) + 2*(2*(1+q1) + xb)*bb*q4/w)
    m['C10a'] = ze - al - ga*ga - q3 - 2*be*(q3+q4)
    m['C10b'] = ze + th - 2*q1 - (1-q1) - q3 - 2*be*(q3+q4) - ga*ga
    m["C11 kappa>4t"] = kn - 4*q3
    m["C11 kappa^2>=2M2 t"] = kn*kn - 2*mc*q5
    m["C11 phi<1"] = ze - 8*mc*q5/kn - Dk
    m['C12'] = 1 - 2*(q3 + ep + gk + q1)
    return m

def corner(c, k0):
    c = Fr(c); k0 = Fr(k0)
    e = 1 / root_enclose(k0, 10)                   # k0^(-1/10)
    sc = isq(c)
    q1 = I(1/k0); q2 = 1/isq(k0)
    return q1, q2, c*e**2*e**2, c*sc*e, c*c*c*e**2, c*c*e**2*e, c*c*c*c*c

def certify(c, k0, P, verbose=True):
    m = margins(P, *corner(c, k0)); ok = True; worst = None
    for name, val in m.items():
        val = cv(val); good = val.lo > 0; ok &= good
        if worst is None or val.lo < worst[1]: worst = (name, val.lo)
        if verbose and not good: print(f"   fails: {name}  margin <= {float(val.hi):.3e}")
    return ok, worst

def rejected(c, k0, P):
    try: return not certify(c, k0, P, verbose=False)[0]
    except AssertionError: return True

# ---------- the conditions (C1)-(C12) themselves at a sample point (a check, not part of the proof)
def original(k, t, P):
    k = Fr(k); t = Fr(t); sqrt = isq
    al, be, ga, ep, th, ze = [Fr(P[x]) for x in ('alpha', 'beta', 'gamma', 'eps', 'theta', 'zeta')]
    K = k+1; n = k*k+k+1-t; T = t*K; A0 = t*(k+t); Lam = t*t*(k-t+3)-t
    As = k*k/4; G0 = n*(k+1-4*t); d1 = G0-2*K*As; M1 = n*Lam/d1; d2 = G0-2*K*A0; M = n*Lam/d2
    mu1 = (A0+(K+1)*M)/n; N1 = sqrt(T*Lam)+T*mu1; Bb = t*t+T+N1; Psi = T+Bb
    Lpb = (sqrt(Lam)+mu1*sqrt(T))**2; Lpp = (sqrt(Lam)+(1+mu1)*sqrt(T))**2
    D1 = ga*sqrt(k); s1 = be*(t+sqrt(t*t*t)); ka0 = al*k
    Xb = 2*Psi/(K-D1)+1+M/(D1-1)
    E1 = ep*k; Psp = E1+Bb; g = sqrt(2*Psp); d0 = th*k; Z0 = ze*k*k; kap = (Z0-k)/(k-1)
    def big_root(a2, b1, c0):   # largest x with a2 x^2 - 2 b1 x - c0 <= 0  (upper enclosure)
        return (b1 + sqrt(b1*b1 + a2*c0))/a2
    a1 = 2*M/ka0; be1 = 4*M/ka0**2; A1 = 5*t*a1 + be1*t*(6*t+s1); B1 = be1*t*sqrt(Lpp)
    Rb = big_root((ka0-2*t)**2, Lpp*A1, Lpp*(B1**2 + 2*be1*t*Bb))
    a2_ = 2*M/kap + t*sqrt(2*M)/kap; be2 = 4*M/kap**2; A2 = 5*t*a2_ + be2*t*(6*t+s1); B2 = be2*t*sqrt(Lpp)
    Db = big_root((kap/2)**2, Lpp*A2, Lpp*(B2**2 + 2*be2*t*Bb))
    pp = 1+T/As; x = t+1+(t*(t+1)*k+2*t*t)/As; zeta = pp*pp+k*x/As; ls = T+M
    W1 = 2*ls+M+t*t+sqrt(ls*Lam)+ls*mu1
    w = d0-ka0
    Pv = lambda u: cv(u).lo > 0
    Nn = lambda u: cv(u).lo >= 0
    Q = {}
    Q[1] = Pv(k+1-4*t) and Nn(As-A0) and Pv(d1)
    Q[2] = Nn(As+T-(n-k*k/zeta))
    Q[3] = Nn(A0-M1) and Pv(d2)
    Q[4] = Pv(n-W1-(K+M+1))
    Q[5] = Nn(D1-2) and Pv(K-D1) and Nn((K-D1)**2-2*Psi) and Pv(4*t-mu1)
    Q[6] = Pv(ka0-2*t) and Nn(ka0*ka0-2*M*(1+t)) and Nn(E1-(Xb+Lam/((4*t-mu1)**2)+Bb/s1+M/(D1-1)+Rb))
    Q[7] = Nn(K-D1-5*t-3*g-2-E1-d0)
    Q[8] = Nn(n-Psi-(k+2)*(E1+g+1)-Z0) and Pv(Z0-k-2)
    rhs9 = ((1+t)*(10*t*t+Lpb/w) + 2*t*(6*t+s1) + 2*t*(5*t*t+sqrt((10*t*t+Lpb/w)*Lpb/w)) + 2*(2*K+Xb)*Bb/w)
    Q[9] = Pv(d0-2*ka0) and Pv(w*w-rhs9)
    Q[10] = Pv(Z0/k-ka0-(D1*D1+t+2*s1)) and Pv(Z0/k+d0-2-(k-1+t+2*s1+(D1-1)**2))
    Q[11] = Pv(kap-4*t) and Nn(kap*kap-2*M*t) and Pv(Z0-(k-1)*(8*t*M/kap+Db))
    Q[12] = Pv(k+1-2*(t+E1+g+1))
    return [q for q in Q if not Q[q]]

def tmax(c, k):   # floor(c k^(3/5)) exactly
    c = Fr(c); lo, hi = 0, 1
    while (hi/c)**5 <= Fr(k)**3: hi *= 2
    while lo < hi:
        mid = (lo+hi+1)//2
        if (mid/c)**5 <= Fr(k)**3: lo = mid
        else: hi = mid-1
    return lo

ROWS = [  # (c, k0, constants)
    (Fr(1, 100), 10**4,  dict(alpha=Fr(277, 1000), beta=Fr(36), gamma=Fr(234, 1000), eps=Fr(169, 1000), theta=Fr(63, 100),  zeta=Fr(614, 1000))),
    (Fr(347, 5000), 6700000, dict(alpha=Fr(791, 5000), beta=Fr(22699, 1000), gamma=Fr(593, 10000), eps=Fr(389, 2500), theta=Fr(4727, 10000), zeta=Fr(7093, 10000))),
    (Fr(1, 11),  10**10, dict(alpha=Fr(19, 100),   beta=Fr(30), gamma=Fr(49, 1000),  eps=Fr(17, 100),   theta=Fr(495, 1000), zeta=Fr(692, 1000))),
    (Fr(1, 10),  10**11, dict(alpha=Fr(202, 1000), beta=Fr(32), gamma=Fr(105, 1000), eps=Fr(175, 1000), theta=Fr(502, 1000), zeta=Fr(694, 1000))),
    (Fr(3, 20),  10**16, dict(alpha=Fr(245, 1000), beta=Fr(36), gamma=Fr(86, 1000),  eps=Fr(255, 1000), theta=Fr(503, 1000), zeta=Fr(651, 1000))),
    (Fr(1, 5),   10**40, dict(alpha=Fr(329, 1000), beta=Fr(47), gamma=Fr(84, 1000),  eps=Fr(308, 1000), theta=Fr(666, 1000), zeta=Fr(585, 1000))),
]

K1 = [17*10**14, 67*10**5, 46*10**4, 19*10**4, 46*10**2, 56*10**1]   # the numbers k1 of the table, row by row

def gain(c, k):   # interval for c k^(3/5) - sqrt(k)/3
    x = root_enclose(k, 10)
    return Fr(c)*x**2*x**2*x**2 - isq(k)/3

if __name__ == '__main__':
    allok = True
    print("Part 1: margins at the corner")
    for c, k0, P in ROWS:
        ok, worst = certify(c, k0, P); allok &= ok
        print(f" c={c}, k0={k0:.1e}: {'ok' if ok else 'FAIL'}   smallest margin ({worst[0]}) = {float(worst[1]):.3e}")
    print("Part 2: rows with a wrong entry must be rejected")
    planted = []
    for c, k0, P in ROWS:
        planted.append(rejected(c, k0, dict(P, eps=Fr(1, 16))))
        planted.append(rejected(Fr(2, 5), k0, P))
        planted.append(rejected(c, k0, dict(P, beta=Fr(1))))
        planted.append(rejected(max(c, Fr(1, 10)), k0, dict(P, alpha=Fr(1, 50))))
        planted.append(rejected(c, 10**6 if c > Fr(1, 100) else 10**2, P))
    c, k0, P = ROWS[1]                             # wrong rows close to the row with the smallest margins
    h = Fr(3, 10000)
    for name, step in (('eps', -h), ('theta', h), ('theta', -h), ('zeta', h), ('zeta', -h)):
        planted.append(rejected(c, k0, dict(P, **{name: P[name] + step})))
    planted.append(rejected(Fr(350, 5000), k0, P))
    planted.append(rejected(c, 6*10**6, P))
    allok &= all(planted)
    print(f" rejected: {sum(planted)} of {len(planted)}")
    print("Part 3: the conditions of Section 2 at sample points")
    for c, k0, P in ROWS:
        cnt = 0
        for k in (k0, k0+1, 7*k0+3, k0**2):
            tm = tmax(c, k)
            for t in sorted({1, 2, max(1, tm//2), tm}):
                bad = original(k, t, P); allok &= not bad; cnt += 1
                if bad: print(f"  c={c} k={k} t={t}: fails {bad}")
        print(f" c={c}: {cnt} points done")
    print("Part 4: the numbers k1")
    for (c, k0, P), k1 in zip(ROWS, K1):
        unit = 10**(len(str(k1))-2)
        ok = gain(c, k1).lo >= 1 and gain(c, k1-unit).hi < 1; allok &= ok
        print(f" c={c}: k1={k1:.1e} {'ok' if ok else 'FAIL'}; larger than floor(sqrt(k)/3) for all k >= {max(k0, k1):.1e}")
    print("PASS" if allok else "FAIL")
    sys.exit(0 if allok else 1)
