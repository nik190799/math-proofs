# compare_patterns.py: the patterns, radii and caps written in edge_search.cpp (table SPQ, in_union, SPM) are those of Lemma 47 (patterns of third.py and their images under the
# reflections in ab and in x = 1/2), and the caps are those of the settings line III of cover_check.py. Prints the correspondence; last line OK.
import os, re, sys, math
here = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [here, here+'/..']; sys.dont_write_bytecode = True
import third, cover_check
CAP = {'P': 10, 'R': 12, 'Ta': 13, 'Tb': 13, 'L5': 10, 'L3': 10, 'Q': 12, 'PG': 11, 'H': 12}
t = open(here+'/../edge_search.cpp').read(); num = {'H3': math.sqrt(3)/2, 'QA': float(re.search(r'QA = ([.\d]+)', t)[1]), 'QB': float(re.search(r'QB = ([.\d]+)', t)[1])}
b = t[t.index('SPQ = {')+7:]; b = b[:b.index('\n};')]; b = re.sub(r'//.*', '', b)
S = eval('['+re.sub(r'(\d)\.(?=[,}\s])', r'\1.0', b).replace('{', '(').replace('}', ')')+']', {'__builtins__': {}}, num); S = [list(x) for x in S]
M = list(map(int, re.search(r'SPM\[NUN\] = \{([^}]*)\}', t)[1].split(','))); assert len(M) == len(S) == int(re.search(r'NUN = (\d+)', t)[1])
assert 'k < 2 ? .015 : k > 8 ? .01 : SPR' in t and 'SPR = .0235' in t; ok = ','.join(map(str, M)) == cover_check.CAPS['III']; seen = {}
for k, Z in enumerate(S):
    R = .015 if k < 2 else .01 if k > 8 else .0235; hit = []
    for nm, (C, R0) in third.PAT.items():
        for u in (0, 1):
            for v in (1, -1):
                I = [((1-x) if u else x, v*y) for x, y in C]
                if len(I) == len(Z) and all(min(math.dist(p, q) for q in Z) < 1e-12 for p in I): hit.append((nm, u, v)); ok &= R == R0 and M[k] == CAP[nm]
    ok &= len({h[0] for h in hit}) == 1; print(k, 'cap', M[k], 'radius', R, 'pattern', hit); seen.setdefault(hit[0][0] if hit else None, set()).update(h[1:] for h in hit)
ok &= seen.keys() == third.PAT.keys() and all(len(s) == 4 for s in seen.values()); print('OK' if ok else 'DIFFERENT'); sys.exit(not ok)
