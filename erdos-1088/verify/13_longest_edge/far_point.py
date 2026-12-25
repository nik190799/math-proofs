# far_point.py: the finite step of Lemma 32 (one far point; |N| <= 9).  Exact: a SAT encoding, solved by two solvers, and the proof of the
# second solver checked by our own RUP checker (rup.cpp), so that no solver needs to be trusted.
#   python3 far_point.py RUPBINARY
# Points 0..n-1 of N in classes (equal distance from x); x is point n.  One variable for each unordered pair of pairs of N: "|pq| = |rs|".
# A distance |xp| equals |xq| iff p, q are in one class, and never equals a distance inside N.  Clauses (each a proved rule of the lemma):
#   trans  equality of distances is transitive;
#   tame   every four of the n+1 points repeat a distance;
#   circ   no point of N has 5 points of N at one distance                        (H1, circles);
#   bis    no bisector bis(p,q), p, q in N + x, contains 4 of the other points    (H1, lines);
#   refl   if z != w are both on bis(p,q) and on bis(u,v), p, q, u, v different, then |pu| = |qv| and |pv| = |qu|.
# Expected: the class vectors 3331, 3322, 32211, 22221 are UNSAT (Lemma 32); the controls 333, 3222, 3321 are SAT.
import sys, os, subprocess, tempfile
from itertools import combinations as C
from pysat.solvers import Solver
def build(vec):
    n = sum(vec); x = n; cl = [i for i, k in enumerate(vec) for _ in range(k)]
    pts = range(n + 1); N = range(n); pr = list(C(N, 2)); ids = {}
    for e, f in C(pr, 2): ids[(e, f)] = len(ids) + 1
    def E(p, q, r, s):
        a = (min(p, q), max(p, q)); b = (min(r, s), max(r, s))
        if a == b: return True
        if a[1] == x and b[1] == x: return cl[a[0]] == cl[b[0]]
        if a[1] == x or b[1] == x: return False
        return ids[(a, b) if a < b else (b, a)]
    cls = set()
    def add(pos, neg):                     # all of neg true -> one of pos true
        c = []
        for l in pos:
            if l is True: return
            if l is not False: c.append(l)
        for l in neg:
            if l is False: return
            if l is not True: c.append(-l)
        cls.add(tuple(sorted(set(c))))
    for a, b, c in C(pr, 3):
        ab, bc, ac = E(*a, *b), E(*b, *c), E(*a, *c)
        add([ac], [ab, bc]); add([ab], [ac, bc]); add([bc], [ab, ac])
    for q in C(pts, 4):
        ds = list(C(q, 2)); add([E(*d, *e) for d, e in C(ds, 2)], [])
    for z in N:
        for q in C([p for p in N if p != z], 5): add([], [E(z, q[0], z, r) for r in q[1:]])
    for p, q in C(pts, 2):
        for zz in C([z for z in pts if z not in (p, q)], 4): add([], [E(z, p, z, q) for z in zz])
    for z, w in C(pts, 2):
        R = [p for p in pts if p not in (z, w)]
        for (p, q), (u, v) in C(list(C(R, 2)), 2):
            if len({p, q, u, v}) < 4: continue
            an = [E(z, p, z, q), E(w, p, w, q), E(z, u, z, v), E(w, u, w, v)]
            if False in an: continue
            add([E(p, u, q, v)], an); add([E(p, v, q, u)], an)
    if () in cls: return len(ids), None
    return len(ids), [list(c) for c in cls]
rup = sys.argv[1]; ok = True; tmp = tempfile.mkdtemp()
for v, want in (('3331', False), ('3322', False), ('32211', False), ('22221', False), ('333', True), ('3222', True), ('3321', True)):
    nv, cs = build([int(c) for c in v])
    with Solver(name='cadical153', bootstrap_with=cs) as s: r1 = s.solve()
    with Solver(name='glucose4', bootstrap_with=cs, with_proof=True) as s:
        r2 = s.solve(); proof = None if r2 else s.get_proof()
    chk = '-'
    if proof is not None:
        cnf, drup = os.path.join(tmp, v + '.cnf'), os.path.join(tmp, v + '.drup')
        with open(cnf, 'w') as f: f.write(f'p cnf {nv} {len(cs)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cs))
        with open(drup, 'w') as f: f.write('\n'.join(proof) + '\n')
        out = subprocess.run([rup, cnf, drup], capture_output=True, text=True).stdout.strip(); chk = out
    good = r1 == want and r2 == want and (want or chk.startswith('VERIFIED'))
    ok &= good
    print(v, 'variables', nv, 'clauses', len(cs), 'cadical', 'SAT' if r1 else 'UNSAT', 'glucose', 'SAT' if r2 else 'UNSAT', 'rup:', chk, 'OK' if good else 'PROBLEM', flush=True)
print('far point lemma: class vectors 3331, 3322, 32211, 22221 impossible, |N| <= 9:', 'CONFIRMED' if ok else 'FAILED')
sys.exit(0 if ok else 1)
