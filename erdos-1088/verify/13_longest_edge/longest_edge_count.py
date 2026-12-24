# The count in the proof of Proposition 46 (longest edge), in integers.  |S| >= 22, so f + na + nb = |Y| >= 15.
# Left side L = f(f-1)/2 + f m of (1), right side R = 5f + 4m - 1 + e + k + u(u-1)/2, m = na + nb.  (1) says L <= R; it must fail in all cases.
#   na <= 3; e_a = 0 if na = 3, else at most 2 na.  Cases for b:
#   crowded, |X_b| = 5: nb <= 4, k = u = 0, e = e_a;   crowded, |X_b| = 4: nb <= 3, k = u = 0, e = e_a + nb;
#   not crowded: nb <= 3, k = max(1,u), u <= min(5,f), e = e_a + e_b with e_b = 0 if nb = 3, else 2 nb.
# For f + m > 5 the difference L - R does not decrease with f, so f <= 60 is more than enough: the smallest f decides.
from math import comb
SIZE = 22; YMIN = SIZE - 7
def right(f, na, nb, kind, u):
    ea = 0 if na == 3 else 2 * na; eb = 0 if nb == 3 else 2 * nb; m = na + nb
    k, e, u = {'crowded5': (0, ea, 0), 'crowded4': (0, ea + nb, 0), 'free': (max(1, u), ea + eb, u)}[kind]
    return 5 * f + 4 * m - 1 + e + k + comb(u, 2)
best = {}; cases = fails = 0
for f in range(61):
    for na in range(4):
        for nb in range(5):
            if f + na + nb < YMIN: continue
            for kind in ('crowded5', 'crowded4', 'free'):
                if nb == 4 and kind != 'crowded5': continue
                for u in range(min(5, f) + 1) if kind == 'free' else (0,):
                    L, R = comb(f, 2) + f * (na + nb), right(f, na, nb, kind, u); cases += 1; fails += L <= R
                    key = ('not crowded' if kind == 'free' else 'crowded', na + nb)
                    if key not in best or L - R < best[key][0]: best[key] = (L - R, f, L, R, na, nb)
print('b            m   f    L    R   L-R  (na,nb)')
for key in sorted(best): d, f, L, R, na, nb = best[key]; print('%-11s %2d  %2d  %3d  %3d  %3d   (%d,%d)' % (key + (f, L, R, d, na, nb)))
print('cases', cases, 'cases in which (1) can hold', fails, 'smallest L - R', min(v[0] for v in best.values()))
raise SystemExit(fails > 0)
