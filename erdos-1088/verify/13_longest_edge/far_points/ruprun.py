# ruprun.py n k RUP: Lemma 33, first encoding (multi.py, pair.py, nine.py).  Every table of class partitions of the first two far points is UNSAT by
# glucose4, and its proof is checked by RUP = compiled ../rup.cpp (forward RUP check).  Last line: n, k, counts; exit 0 iff every table is verified.
import sys,time,subprocess,tempfile,os,multi,pair
from pysat.solvers import Solver
n,k,rup=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; t=time.time()
ok=[v for v in pair.vecs(n)]                    # ALL class vectors (none filtered by a solver)
seen=set(); TMP=tempfile.mkdtemp()
for i,u in enumerate(ok):
    for v in ok[i:]:
        for m in pair.tables(u,v): seen.add(pair.key(m))
c=dict(tables=len(seen),verified=0,sat=0,trivial=0,bad=0); left=[]
for m in sorted(seen,reverse=True):
    nv,cs,E=multi.build(n,k,multi.fixed(m),False)
    if cs is None: c['trivial']+=1; continue
    with Solver(name='glucose4',bootstrap_with=cs,with_proof=True) as s:
        if s.solve(): c['sat']+=1; left.append(m); continue
        pf=s.get_proof()
    a,b=os.path.join(TMP,'x.cnf'),os.path.join(TMP,'x.drup')
    open(a,'w').write(f'p cnf {nv} {len(cs)}\n'+''.join(' '.join(map(str,q))+' 0\n' for q in cs)); open(b,'w').write('\n'.join(pf)+'\n')
    o=subprocess.run([rup,a,b],capture_output=True,text=True).stdout.strip()
    c['verified' if o.startswith('VERIFIED') else 'bad']+=1
    if (c['verified']%40)==1: print(c,'%.0fs'%(time.time()-t),flush=True)
print('n',n,'k',k,c,'%.0fs'%(time.time()-t),left[:5],flush=True)
print('Lemma 33 (%d,%d):'%(n,k),'VERIFIED' if c['verified']==c['tables'] else 'NOT VERIFIED'); sys.exit(0 if c['verified']==c['tables'] else 1)
