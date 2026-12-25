# Lemma 34, second program: the final clauses are built again from the stored lemmas (WORK/lemmas.pkl) and solved by a second SAT solver, Glucose,
# for all six types, each with the lemmas that were known when search.py finished it; and two planted errors.   python3 recheck.py WORK
# The solver is trusted here as well: no refutation is written out or checked.
import sys, itertools as it, pickle, time
import patterns as alg
from encoding import Enc
from angles import images, syms
from search import alg_images, SIZES
from pysat.solvers import Glucose4
lp,ap,res,refd,cut=pickle.load(open(sys.argv[1]+'/lemmas.pkl','rb'))
def blockv(v,e):
    return [[(-1 if v[i]==v[j] else 1)*e.ev[e.pid[f[a],f[b]],e.pid[f[c],f[d]]]
             for (i,(a,b)),(j,(c,d)) in it.combinations(enumerate(e.pairs),2)] for f in syms(e)]
def solve(sz,last=True):
    e=Enc(sz); s=Glucose4(bootstrap_with=e.C); n,m=cut[sz]
    for l,c in lp[:n]:
        for x in images(l,c,e): s.add_clause(list(x))
    for a in ap[:m]:
        for x in alg_images(*a,e): s.add_clause(list(x))
    for z,v in refd+[(z,v) for z,L in res.items() for v in L if last]:
        if z==sz:
            for x in blockv(v,e): s.add_clause(x)
    return s.solve()
bad=0
for sz in SIZES:
    t=time.time(); r=solve(sz); bad+=r is not False
    print('Glucose, sizes',sz,'SATISFIABLE' if r else 'unsatisfiable','seconds',round(time.time()-t),flush=True)
if res[3,3,2]:
    r=solve((3,3,2),last=False); bad+=not r; print('control: (3,3,2) without the patterns of last_patterns.py:','satisfiable' if r else 'UNSATISFIABLE',flush=True)
P5=alg.canon((0,1,1,0,0,1,1,0,1,0),5,False)          # the regular pentagon
r=alg.refuted(P5,5,False); bad+=r; print('control: regular pentagon refuted:',r)
o=alg.det3; alg.det3=lambda M:o(M)+M[0][0]**3; alg.refuted.cache_clear()
r=alg.refuted(P5,5,False); bad+=not r; print('planted error (wrong determinant), regular pentagon refuted:',r); alg.det3=o
print('RESULT recheck:','all six types unsatisfiable, controls as expected' if not bad else 'PROBLEMS %d'%bad); sys.exit(bad>0)
