#!/usr/bin/env python3
"""verify_all.py -- exact re-check of every certificate used in the proof of n(4) >= 33 (no jam of total 32),
palettes n = 13..19.  Reads only the files of this folder.

Run:   python3 verify_all.py              all palettes (about 18 minutes on 4 cores, < 4 GB RAM)
       python3 verify_all.py 16 17        only the palettes named (each palette can be checked on its own)
       python3 verify_all.py --combine A.log B.log ...   concatenate logs of palette-group runs and certify their union

Every palette is checked by one or more scripts (listed in JOBS below and in README.md).  Each script regenerates its
censuses, checks every law from the definitions, computes the relevant probabilities exactly and tests the first-moment
inequality in exact arithmetic; it ends with a fixed success line.  This driver runs the scripts (at most 4 CPU cores
at a time), prints their complete output in a fixed order, requires exit status 0, the success line, and the absence
of the words FAILED / DISAGREES / MISMATCH, and finally prints one line per palette and, if all seven palettes pass,
the last line  ALL PALETTES CERTIFIED.
"""
import os, sys, time, subprocess, threading, math

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable

# (palette, name, working directory, arguments, success line (substring), CPU weight)
JOBS = [
    (13, 'one star, x blue', 'n13', ['check_n13.py'], 'PALETTE n=13: CERTIFIED', 4),
    (14, 'one star, x blue / x-bit; cell (8,4)', 'n14', ['check_n14.py'], 'PALETTE n=14: CERTIFIED', 4),
    (15, 'one star: P_0..P_6, x-bit, structure-free and extension laws', 'n15', ['check_n15.py'], 'PALETTE n=15: CERTIFIED', 4),
    (16, 'at most one colour of degree 5', 'n16/caseA', ['check_two5.py'], 'N_out=23: CERTIFIED', 1),
    (16, 'sided one-star tables, two-star kinds, cases (A)/(B) reduced to K1, K2', 'n16/tables', ['sided16.py'], 'ALL CHECKS PASSED', 4),
    (16, 'kinds K1 = 3M3N@(9,9), K2 = 2M4N@(10,8)', 'n16/k1k2', ['check_k1k2.py'], 'ALL CHECKS PASSED', 4),
    (16, 'extension-law cells and profile enumeration', 'n16/cells', ['check_cells.py'], 'CASE SPLIT: e = 0 -> 16 x (8;4,4)', 4),
    (16, 'type (9;5,4) at e = 1 (pruned base tree)', 'n16/type954', ['check_type954.py'], 'ALL CHECKS PASSED', 4),
    (17, 'Lemma M* kinds', 'n17', ['check_mstar.py'], 'Lemma M* kinds: CERTIFIED', 1),
    (17, 'Lemma H* tables', 'n17', ['check_mstar.py', 'H'], 'Lemma H* tables (k distinct triples, by complement = k hit triples): CERTIFIED', 1),
    (17, 'case (gamma): K1, K2, K3 with the free x-bit; m = 3', 'n17', ['check_gamma.py'], 'Case (gamma) kinds: CERTIFIED', 1),
    (17, 'case (alpha): sided tables, cell enumeration, Lemma A4 data', 'n17', ['check_alpha.py'], 'Case (alpha): CERTIFIED', 1),
    (18, 'case A: two colours of degree 6 (types I, II)', 'n18/caseA', ['check_caseA.py'], 'N <= 32: CERTIFIED', 4),
    (18, 'case B: kind M2', 'n18/caseB', ['check_caseB.py', 'M2'], "N_out=19: CERTIFIED", 1),
    (18, 'case B: kind H', 'n18/caseB', ['check_caseB.py', 'H'], "N_out=19: CERTIFIED", 1),
    (19, 'two colours of degree 6', 'n19', ['check_n19.py'], 'PALETTE n=19: CERTIFIED', 4),
]
BAD = ('FAILED', 'DISAGREES', 'MISMATCH', 'Traceback', 'NOT CERTIFIED')


def run_jobs(jobs, budget=4):
    """run jobs with total CPU weight <= budget; long single-process jobs are started first."""
    env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
    order = sorted(range(len(jobs)), key=lambda i: (jobs[i][5], i))       # weight-1 jobs first
    res = {}
    running = {}
    lock = threading.Lock()
    done_ev = threading.Event()

    def worker(i):
        pal, name, cwd, args, ok_line, w = jobs[i]
        t = time.time()
        p = subprocess.run([PY, '-u'] + args, cwd=os.path.join(HERE, cwd), env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        with lock:
            res[i] = (p.returncode, p.stdout, time.time() - t)
            del running[i]
            print('  [finished %-4s %-58s %6.0f s, exit %d]' % ('n=%d' % pal, name[:58], res[i][2], p.returncode), flush=True)
        done_ev.set()
    pending = list(order)
    while pending or running:
        with lock:
            used = sum(jobs[i][5] for i in running)
            start = []
            for i in list(pending):
                w = jobs[i][5]
                if used + w <= budget or (not running and not start):
                    start.append(i); used += w; pending.remove(i)
                elif w == 4:
                    break
            for i in start:
                running[i] = threading.Thread(target=worker, args=(i,))
        for i in start:
            running[i].start()
        done_ev.wait(5); done_ev.clear()
    return res


def combine(paths):
    """--combine LOG...: concatenate the logs of runs made palette by palette and certify the union.  A palette counts
    only if some log contains its line 'PALETTE n=..: CERTIFIED' in its summary and that run ended with a success line."""
    got = set()
    print('verify_all.py --combine: outputs of %d runs of verify_all.py, made palette group by palette group' % len(paths))
    for p in paths:
        txt = open(p).read()
        print('\n' + '#' * 110 + '\n# run: %s\n' % os.path.basename(p) + '#' * 110)
        print(txt.rstrip())
        lines = txt.rstrip().split('\n')
        if not (lines[-1] == 'ALL PALETTES CERTIFIED' or (lines[-1].startswith('PALETTES [') and ' CERTIFIED' in lines[-1])):
            continue
        summ = txt[txt.rindex('== summary =='):]
        for n in range(13, 20):
            if ('PALETTE n=%d: CERTIFIED' % n) in summ:
                got.add(n)
    print('\n== combined summary ==')
    for n in range(13, 20):
        print('PALETTE n=%d: %s' % (n, 'CERTIFIED' if n in got else 'NOT CERTIFIED'))
    if got == set(range(13, 20)):
        print('ALL PALETTES CERTIFIED')
        return 0
    print('NOT CERTIFIED')
    return 1


def main():
    if len(sys.argv) > 1 and sys.argv[1] == '--combine':
        return combine(sys.argv[2:])
    want = sorted({int(a) for a in sys.argv[1:]}) or list(range(13, 20))
    assert all(13 <= n <= 19 for n in want)
    t0 = time.time()
    print('verify_all.py: certificates for n(4) >= 33 (no jam of total 32); palettes %s' % want)
    print('== hand arithmetic ==')
    # Lemma 3.3: 12 colours, level 6: each list fails with probability C(8,6)/C(12,6) = C(8,2)/C(12,6) = 1/33
    assert math.comb(12, 6) == 33 * math.comb(8, 6) and math.comb(8, 6) == math.comb(8, 2)
    print('  n <= 12: C(12,6) = 924 = 33 * C(8,6) = 33 * 28, so a jam on <= 12 colours has total >= 33')
    # n = 20: 3d >= 19 gives d >= 7, degree sum >= 140 > 128 = 4 * 32
    assert 3 * 6 < 19 and 20 * 7 > 4 * 32
    print('  n = 20: every degree >= 7 (3d >= 19), degree sum >= 140 > 128')
    print('  n >= 21: C(n,2) >= 210 > 192 = 6 * 32 (pair count)'); assert math.comb(21, 2) > 6 * 32
    print('  degree bounds: n=13: 4 <= d_min <= 9; n=14: 5..9; n=15: d >= 5; n=16: d >= 5; n=17, 18, 19: d >= 6')
    assert 13 * 10 > 128 and 14 * 10 > 128 and 3 * 4 < 13 and 3 * 4 < 14 and 3 * 5 < 16 and 3 * 6 >= 17
    print('  n=18 case B degree multisets and n=19 two degree-6 colours: 6 + 18*7 = 132 > 128; 6 + 17*7 = 125 <= 128')
    assert 6 + 18 * 7 > 128 and 6 + 17 * 7 <= 128
    jobs = [j for j in JOBS if j[0] in want]
    print('== running %d check scripts ==' % len(jobs), flush=True)
    res = run_jobs(jobs)
    ok_pal = {n: True for n in want}
    for i, (pal, name, cwd, args, ok_line, w) in enumerate(jobs):
        rc, out, dt = res[i]
        print('\n' + '=' * 110)
        print('== n = %d: %s  [%s/%s, %.0f s]' % (pal, name, cwd, ' '.join(args), dt))
        print('=' * 110)
        print(out.rstrip())
        good = rc == 0 and ok_line in out and not any(b in out for b in BAD)
        print('-- %s' % ('PASSED' if good else 'FAILED (exit %d, success line %s)' % (rc, 'present' if ok_line in out else 'missing')))
        ok_pal[pal] &= good
    print('\n== summary ==')
    for n in want:
        nj = sum(1 for j in jobs if j[0] == n)
        print('PALETTE n=%d: %s  (%d check script%s)' % (n, 'CERTIFIED' if ok_pal[n] else 'NOT CERTIFIED', nj, 's' if nj > 1 else ''))
    print('elapsed %.0f s' % (time.time() - t0))
    if all(ok_pal.values()) and want == list(range(13, 20)):
        print('ALL PALETTES CERTIFIED')
        return 0
    if all(ok_pal.values()):
        print('PALETTES %s CERTIFIED (run without arguments to check all seven)' % want)
        return 0
    print('NOT CERTIFIED')
    return 1


if __name__ == '__main__':
    sys.exit(main())
