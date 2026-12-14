#!/usr/bin/env python3
"""check_cells.py -- exact verifier for cells (palette n = 16, N = 32).
(1) re-checks sided16's one-star tables (sided16/certs/star_U15_k*.json) with sided16's own exact routine;
(2) checks every extension-law cell in certs/cell_*.json.gz: base census rebuilt with completeness count, one law per class,
    validity of every row, exact E = Lo p_out + Ro p_in + (l-kL) m3 + (r-kR) c3 < 1 (see ext16.py);
(3) redoes the case split: for each e (|L| = 16+e >= |R| WLOG), the open types are those closed by neither (1) nor (2);
    lists the types occurring in some profile (16 colours, sum d = 128, sum l = 4(16+e), at most one colour of degree 5)."""
import os, sys, json, gzip, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ext16
import sided16 as VN
import core32 as V
def chk(arg):
    L, kL, kR, a = arg
    return ext16.exact(L, kL, kR, *a)
def occurring(e, O, k5max=1):
    F = [{(0, 0, 0)}]
    for c in range(16):
        F.append({(sd + d, sl + l, k5 + (d == 5)) for (sd, sl, k5) in F[-1] for (d, l, r) in O
                  if sd + d <= 128 and sl + l <= 4 * (16 + e) and k5 + (d == 5) <= k5max})
    B = [{(128, 4 * (16 + e), k) for k in range(k5max + 1)} & F[16]]; occ = set(); prof = []
    for c in range(16, 0, -1):
        nb = set()
        for st in F[c - 1]:
            for t in O:
                if (st[0] + t[0], st[1] + t[1], st[2] + (t[0] == 5)) in B[-1]: nb.add(st); occ.add(t)
        B.append(nb)
    return occ
def main():
    t0 = time.time(); P = Pool(4)
    # (1) sided16 tables
    TAB = {}
    for k in range(6):
        J = json.load(open(os.path.join(HERE, '..', 'tables', 'certs', f'star_U15_k{k}.json')))
        cl = sorted(V.nobit_classes(k, 15)) if k else [()]
        if k: VN.census_count_check(cl, [0] * k, 15)
        lawmap = {tuple(sorted(c['types'])): c for c in J['classes']}
        assert set(lawmap) == {tuple(sorted(t)) for t in cl}
        for j, (Lo, Ro) in enumerate(J['splits']):
            res = P.map(VN.check_law, [(tuple(ty), 'M' * k, 15, {**lawmap[tuple(sorted(ty))]['laws'][j], 'masks': lawmap[tuple(sorted(ty))]['masks'], 'sizes': lawmap[tuple(sorted(ty))]['sizes']}, Lo, Ro) for ty in cl], chunksize=4)
            w = max(r[2] for r in res); assert w < 1; TAB[(k, Lo, Ro)] = w
    print(f'(1) sided16 one-star tables re-checked: {len(TAB)} (k, Lo, Ro) entries, all < 1 ({time.time()-t0:.0f} s)', flush=True)
    def T(k, Lo, Ro): return any(kk == k and a >= Lo and b >= Ro for (kk, a, b) in TAB)
    def closed1(d, l, r, e):
        Lo, Ro = 16 + e - l, 16 - e - r
        return (l <= 5 and T(l, Lo, Ro)) or (r <= 5 and T(r, Ro, Lo))
    # (2) cells
    CD = os.path.join(HERE, 'certs'); CELL = {}; cens = {}; stats = {}
    for fn in sorted(os.listdir(CD)):
        if not fn.startswith('cell_'): continue
        J = json.load(gzip.open(os.path.join(CD, fn), 'rt'))
        e, d, l, r, sw, kL, kR = J['e'], J['d'], J['l'], J['r'], J['swap'], J['kL'], J['kR']
        assert fn == f'cell_e{e}_d{d}_l{l}_r{r}.json.gz' and l + r == d
        Lo, Ro = 16 + e - l, 16 - e - r
        assert 0 <= Lo and 0 <= Ro
        a = (r, l, Ro, Lo) if sw else (l, r, Lo, Ro)      # side exchange (Lemma 2.2) if swap
        assert list(a) == J['args'] and kL <= a[0] and kR <= a[1]
        if (kL, kR) not in cens: cens[(kL, kR)] = set(ext16.census(kL, kR))
        assert {tuple(sorted(L['types'])) for L in J['laws']} == cens[(kL, kR)] and len(J['laws']) == len(cens[(kL, kR)])
        Es = P.map(chk, [(L, kL, kR, a) for L in J['laws']], chunksize=4)
        w = max(Es); assert w < 1, ('FAIL', fn)
        CELL[(e, d, l, r)] = w; stats[(kL, kR)] = stats.get((kL, kR), 0) + 1
    P.close()
    print(f'(2) extension-law cells checked: {len(CELL)}; by base (kL,kR): {dict(sorted(stats.items()))}; worst E = {float(max(CELL.values())):.6f} ({time.time()-t0:.0f} s)', flush=True)
    # (3) case split
    PROF = {}
    for e in range(16):
        O = [(d, l, d - l) for d in range(5, 33) for l in range(d + 1) if l <= 16 + e and d - l <= 16 - e
             and not closed1(d, l, d - l, e) and (e, d, l, d - l) not in CELL]
        occ = sorted(occurring(e, O))
        assert e <= 1 or not occ, ('surviving profile at e', e)
        print(f'  e={e}: types occurring in a surviving profile: {occ}')
        if e <= 1:
            # (4) explicit profiles; at e = 1 the type (9;5,4) is closed separately (../type954/), so it is removed here
            O2 = [t for t in occ if not (e == 1 and t == (9, 5, 4))]
            occ2 = sorted(occurring(e, O2))
            profs = []
            def rec(i, left, sd, sl, k5, cur):
                if left == 0:
                    if sd == 128 and sl == 4 * (16 + e): profs.append(dict(cur))
                    return
                if i == len(occ2): return
                d, l, r = occ2[i]
                for c in range(left, -1, -1):
                    if sd + c * d > 128 or sl + c * l > 4 * (16 + e) or k5 + c * (d == 5) > 1: continue
                    rec(i + 1, left - c, sd + c * d, sl + c * l, k5 + c * (d == 5), cur + ([(occ2[i], c)] if c else []))
            rec(0, 16, 0, 0, 0, [])
            PROF[e] = profs
            print(f'  e={e}: surviving profiles' + (' once (9;5,4) is excluded' if e == 1 else '') + f': {profs}')
    assert PROF[0] == [{(8, 4, 4): 16}], PROF[0]
    assert PROF[1] == [{(8, 4, 4): 12, (8, 5, 3): 4}], PROF[1]
    print('CASE SPLIT: e = 0 -> 16 x (8;4,4) [case A]; e = 1 -> 12 x (8;4,4) + 4 x (8;5,3) [case B] or a colour of type (9;5,4); e >= 2 -> none')
    print(f'DONE ({time.time()-t0:.0f} s)')
if __name__ == '__main__':
    main()
