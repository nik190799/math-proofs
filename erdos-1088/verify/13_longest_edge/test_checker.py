# test_checker.py LIST_CHART4 LIST_CHART2 : planted errors in two right lists must all be refused; artificial complete covers: accepted / refused.
# The settings lines I, II, III are accepted; every other one is refused.
import sys, os, subprocess, tempfile
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here); import cover_check as K
D = tempfile.mkdtemp(); bad = 0
def run(ch, files): return subprocess.run([sys.executable, here + '/cover_check.py', str(ch)] + files, capture_output=True, text=True).stdout.strip().split('\n')
def expect(name, ch, files, want):
    global bad
    o = run(ch, files); ok = o[-1] == want; bad += not ok; print('ok  ' if ok else 'FAIL', name, '->', o[-1], '|', o[0][-90:] if len(files) == 1 else o[-2][-60:])
for ch, src in ((4, sys.argv[1]), (2, sys.argv[2])):
    T = open(src).read().split('\n'); B = T[2:-2]; e = T[-2].split(); f = D + '/x.txt'
    def w(head=None, sett=None, body=None, n=None, last=None, tail=''):
        b = B if body is None else body; d = list(e); d[2] = str(sum(x[0] != 'X' for x in b) if n is None else n)
        open(f, 'w').write('\n'.join([head or T[0], sett or T[1]] + b + [last or ' '.join(d)]) + '\n' + tail)
    def first(t): return next(i for i, x in enumerate(B) if x[0] == t)
    def swap(i, x): return B[:i] + x + B[i + 1:]
    w(); expect('unchanged', ch, [f], 'PART')
    i = first('C'); v = B[i].split(); P = 'PROBLEMS'
    w(body=swap(i, [])); expect('a closed box removed (hole)', ch, [f], P)
    w(body=swap(i, [B[i], B[i]])); expect('a box twice', ch, [f], P)
    o = next(x for x in B if x[0] == 'C' and x != B[i] and K.vol(tuple(map(int, x.split()[1:]))) == K.vol(tuple(map(int, v[1:]))))
    w(body=swap(i, [o])); expect('hole and overlap with the right volume', ch, [f], P)
    m = (int(v[5]) + int(v[6])) // 2; w(body=swap(i, [' '.join(v[:6] + [str(m)])])); expect('half a box missing', ch, [f], P)
    q = swap(i, [' '.join(v[:6] + [str(int(v[6]) - 1)])]); w(body=q); expect('one unit missing', ch, [f], P)
    for t in 'DNMXUOS': w(body=swap(i, [t + B[i][1:]])); expect('a closed box called ' + t, ch, [f], P)
    w(last=' '.join(['NOT_CLOSED'] + e[1:])); expect('NOT_CLOSED', ch, [f], P)
    w(last=B[-1]); expect('list cut off', ch, [f], P)
    w(n=1); expect('box count', ch, [f], P)
    w(head=T[0][:-2] + '13'); expect('target 13', ch, [f], P)
    for a, b in (('CLUS=1', 'CLUS=3'), ('SM25=121.0001', 'SM25=25.0001'), ('SMALL=1', 'SMALL=2'), ('0.0235', '0.03'), (':.01,1', ':.01,0'), ('L39=0', 'L39=1'), ('RULE=0', 'RULE=13'), ('ORDER=4-96u', 'ORDER=6-96u') if ch == 4 else ('0.0454', '0.08')):
        assert a in T[1]; w(sett=T[1].replace(a, b)); expect('setting ' + b, ch, [f], P)
    for k in K.CAPS: w(sett=K.settings(ch, k)); expect('settings line ' + k, ch, [f], 'PART')
    c = K.CAPS['III'].split(',')                                        # planted errors in the caps: each cap smaller by one, and other lists of caps
    for i in range(len(c)): x = list(c); x[i] = str(int(c[i]) - 1); w(sett=K.settings(ch, 'III').replace(K.CAPS['III'], ','.join(x))); expect('cap %d of III smaller' % (i + 1), ch, [f], P)
    for name, x in (('caps of III without the last one', c[:-1]), ('caps of III for the eleven first patterns only', c[:11]), ('one cap too many', c + ['12']), ('caps in another order', c[2:] + c[:2]), ('caps of I with 11 for (H)', K.CAPS['I'].split(',') + ['11'] * 4), ('no caps', [])):
        w(sett=K.settings(ch, 'III').replace(K.CAPS['III'], ','.join(x))); expect(name, ch, [f], P)
    w(sett=K.settings(6 - ch, 'III')); expect('settings line of the other case', ch, [f], P); w(sett=K.settings(ch, 'III') + ' '); expect('settings line with a blank at the end', ch, [f], P)
    h = T[0].split(); h[3] = str(int(h[3]) + 1); w(head=' '.join(h)); expect('header slab too wide', ch, [f], P)
    expect('list under the wrong chart', 6 - ch, [src], P)
# complete artificial covers (one closed box a block)
def cover(ch, start=4, drop=None, first=None):
    F = []; J0, J1, K0, K1 = K.REG[ch]
    for k in range(start, 96):
        for p in range(3):
            if (k, p) == drop: continue
            r = [K.U * k // 96, K.U * (k + 1) // 96, 17 * K.H * p, 17 * K.H * (p + 1)]
            if first and k == start: r[0] = first
            f = D + '/%d_%d.txt' % (k, p); F.append(f)
            open(f, 'w').write('H %d %d %d %d %d 12\n%s\nC %d %d %d %d %d %d\nDONE boxes 1 open 0 seconds 0\n' % (ch, *r, K.settings(ch, 'III' if p else 'I'), *r, K0, K1))
    return F
for ch in (4, 1, 2):
    expect('chart %d: full' % ch, ch, cover(ch), 'COVERED'); expect('chart %d: one block missing' % ch, ch, cover(ch, drop=(50, 1)), 'PART')
    expect('chart %d: from K = 5' % ch, ch, cover(ch, 5), 'PART'); expect('chart %d: from 43691 > 2^20/24' % ch, ch, cover(ch, first=43691), 'PART')
print('ALL AS EXPECTED' if not bad else '%d FAILURES' % bad)
