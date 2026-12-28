# test_checker.py LIST_CHART4 LIST_CHART2 : planted errors in two right lists must all be refused; artificial complete covers: accepted / refused.
# The standard settings line is accepted, that of edge_search_r.cpp only for the block named in cover_check.py; every other one is refused.  An optional third argument: a list of edge_search_r.cpp for this block.
import sys, os, subprocess, tempfile
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here); import cover_check as K
D = tempfile.mkdtemp(); bad = 0
def run(ch, files): return subprocess.run([sys.executable, here + '/cover_check.py', str(ch)] + files, capture_output=True, text=True).stdout.strip().split('\n')
def expect(name, ch, files, want):
    global bad
    o = run(ch, files); ok = o[-1] == want; bad += not ok; print('ok  ' if ok else 'FAIL', name, '->', o[-1], '|', o[0].split('.txt ')[-1][-100:] if len(files) == 1 else o[-2][-60:])
for ch, src in ((4, sys.argv[1]), (2, sys.argv[2])):
    T = open(src).read().split('\n'); B = T[2:-2]; e = T[-2].split(); f = D + '/x.txt'
    def w(head=None, sett=None, body=None, n=None, last=None, tail=''):
        b = B if body is None else body; d = list(e); d[2] = str(sum(x[0] != 'X' for x in b) if n is None else n)
        open(f, 'w').write('\n'.join([head or T[0], sett or T[1]] + b + [last or ' '.join(d)]) + '\n' + tail)
    def first(t): return next(i for i, x in enumerate(B) if x[0] == t)
    def swap(i, x): return B[:i] + x + B[i + 1:]
    w(); expect('unchanged', ch, [f], 'PART')
    vol = lambda x: K.vol(tuple(map(int, x.split()[1:]))); cv = [vol(x) for x in B if x[0] == 'C']; i = next(i for i, x in enumerate(B) if x[0] == 'C' and cv.count(vol(x)) > 1 and int(x.split()[6]) - int(x.split()[5]) > 1); v = B[i].split(); P = 'PROBLEMS'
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
    w(head=T[0][:-2] + '12'); expect('target 12', ch, [f], P)
    for a, b in (('CLUS=1', 'CLUS=3'), ('SM25=529.001', 'SM25=121.0001'), ('SMALL=1', 'SMALL=2'), ('0.0235', '0.03'), (':.01,1', ':.01,0'), ('L39=0', 'L39=1'), ('RULE=0', 'RULE=13'), ('DCAP=6', 'DCAP=5'), ('RHO=0.02173913', 'RHO=0.0416666'), ('UR=0.0111', 'UR=0.0235'), ('TIER=1', 'TIER=2'), ('VC=1', 'VC=1 R15=1:0'), ('VC=1', 'VC=1 R15=1:1'), ('ORDER=2-96u', 'ORDER=4-96u') if ch == 4 else ('0.0217', '0.0454')):
        assert a in T[1]; w(sett=T[1].replace(a, b)); expect('setting ' + b, ch, [f], P)
    c = K.CAPS.split(',')                                               # planted errors in the caps: each cap smaller by one, and other lists of caps
    for i in range(len(c)): x = list(c); x[i] = str(int(c[i]) - 1); w(sett=K.settings(ch).replace(K.CAPS, ','.join(x))); expect('cap %d smaller' % (i + 1), ch, [f], P)
    for name, x in (('caps without the last one', c[:-1]), ('one cap too many', c + ['12']), ('caps in another order', c[2:] + c[:2]), ('no caps', [])):
        w(sett=K.settings(ch).replace(K.CAPS, ','.join(x))); expect(name, ch, [f], P)
    w(sett=K.settings(6 - ch)); expect('settings line of the other case', ch, [f], P); w(sett=K.settings(ch) + ' '); expect('settings line with a blank at the end', ch, [f], P)
    h = T[0].split(); h[3] = str(int(h[3]) + 1); w(head=' '.join(h)); expect('header slab too wide', ch, [f], P)
    expect('list under the wrong chart', 6 - ch, [src], P)
# complete artificial covers (one closed box a block)
def cover(ch, start=2, drop=None, first=None):
    F = []; J0, J1, K0, K1 = K.REG[ch]
    for k in range(start, 96):
        for p in range(3):
            if (k, p) == drop: continue
            r = [K.U * k // 96, K.U * (k + 1) // 96, 17 * K.H * p, 17 * K.H * (p + 1)]
            if first and k == start: r[0] = first
            f = D + '/%d_%d.txt' % (k, p); F.append(f)
            open(f, 'w').write('H %d %d %d %d %d 11\n%s\nC %d %d %d %d %d %d\nDONE boxes 1 open 0 seconds 0\n' % (ch, *r, K.settings(ch), *r, K0, K1))
    return F
for ch in (4, 1, 2):
    expect('chart %d: full' % ch, ch, cover(ch), 'COVERED'); expect('chart %d: one block missing' % ch, ch, cover(ch, drop=(50, 1)), 'PART')
    expect('chart %d: from K = 3' % ch, ch, cover(ch, 3), 'PART'); expect('chart %d: from 22796 > 2^20/46' % ch, ch, cover(ch, first=22796), 'PART')
if len(sys.argv) > 3:
    expect('list of the variant for its block', 4, [sys.argv[3]], 'PART'); T = open(sys.argv[3]).read(); f = D + '/y.txt'
    open(f, 'w').write(T.replace('R15=1:0', 'R15=1:1')); expect('variant with another cap', 4, [f], 'PROBLEMS')
    open(f, 'w').write(T.replace(' R15=1:0', '')); expect('the same block with the standard line', 4, [f], 'PART')
print('ALL AS EXPECTED' if not bad else '%d FAILURES' % bad)
