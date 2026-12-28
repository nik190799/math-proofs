# run_orders.py WORK TABDIR LOGDIR CHART...   (Appendix A)
# Randomised check of the stored orders of vanishing of Section 8.5.  For every chart given:
#  (0) the stored table TABDIR/tab_K (made by driver.py, part 8long) must have the sha256 listed in stored_tables.sha256;
#  (1) the interval run gives the certified table A_K (v >= true order);
#  (2) RUNS (default 5) independent runs of cert_deg, each with its own random prime p = 1 mod 144 in [2^61, 2^62),
#      its own random point of the edge, its own E and its own y (all from /dev/urandom);
#  (3) check.py accepts or rejects every stored order 0 < k <= 8 by the rules (r1), (r2) of Appendix A; it is called with
#      MINRUNS = RUNS and fails (exit 2) if it is given fewer run dumps, so that a chart whose runs stopped is never
#      reported as "rejected 0".
# WORK must contain the compiled programs cert, cert_deg, cert_deg_nt12, cert_deg_nu12 (see run_all.sh, part 8orders).
# Output: LOGDIR/run_s0.txt (one line per run, with the DEGREPORT line: degree and length bounds) and LOGDIR/sq_K.txt.
import json,subprocess,os,sys,time,hashlib
HERE=os.path.dirname(os.path.abspath(__file__)); UP=os.path.join(HERE,'..')
W,TABS,LOG=[os.path.abspath(x) for x in sys.argv[1:4]]; CH=[int(x) for x in sys.argv[4:]] or sorted(int(k) for k in json.load(open(os.path.join(UP,'plan.json'))))
RUNS=int(os.environ.get('RUNS','5')); SQX=os.environ.get('SQX','0')
J=json.load(open(os.path.join(UP,'charts.json')))
for f in range(3): subprocess.run(['cp',os.path.join(UP,'names%d.txt'%f),W],check=True)
SHA=dict(reversed(l.split()) for l in open(os.path.join(HERE,'stored_tables.sha256')))
NT12=set(range(61,70)); NU12={62,65,66}      # truncation: more Taylor coefficients on these charts (Appendix A.7)
os.makedirs(LOG,exist_ok=True); h=open(os.path.join(LOG,'run_s0.txt'),'a'); fail=0
def env(e,**x): return {**os.environ,**{a:str(b) for a,b in e.items()},**{a:str(b) for a,b in x.items()}}
DONE={}
if os.environ.get('RESUME') and os.path.exists(os.path.join(LOG,'run_s0.txt')):   # RESUME=1: charts that were accepted in this log are not run again
  for l in open(os.path.join(LOG,'run_s0.txt')):
    w=l.split()
    if len(w)>4 and w[1]=='CHECK': DONE[int(w[0])]=w[3]=='0'
for k in CH:
  if DONE.get(k): print(k,'accepted before'); continue
  name,f,te,sg,L,T,n,e=J[k]; tab=os.path.join(TABS,'tab_%d'%k)
  raw=open(tab,'rb').read(); sh=hashlib.sha256(raw).hexdigest()
  if raw==bytes(8): print(k,'chart without orders'); continue
  if sh!=SHA['tab_%d'%k]: print(k,'TABLE DIFFERS from stored_tables.sha256'); fail=1; continue
  exe='cert_deg_nu12' if k in NU12 else 'cert_deg_nt12' if k in NT12 else 'cert_deg'
  arg=lambda b:[str(v) for v in [os.path.join(W,b),f,te,sg,1,L[0],L[1],T[0],T[1],14,1e-5,1,1]]
  A=os.path.join(W,'A_%d'%k); t=time.time()
  r=subprocess.run(arg('cert'),cwd=W,env=env(e,DUMP=A),capture_output=True,text=True)
  h.write('%d interval rc %d %.1fs\n'%(k,r.returncode,time.time()-t)); h.flush()
  if r.returncode: print(k,'interval run failed'); fail=1; continue
  runs=[]
  for P in range(1,RUNS+1):
    q=os.path.join(W,'q%d_%d'%(P,k)); t=time.time()
    r=subprocess.run(arg(exe),cwd=W,env=env(e,DUMP=q,FPRUN=1,RANDP=1,RANDPT=1,RANDE=1,RANDY=1,SQX=SQX,SQDUMP=os.path.join(LOG,'sq_%d.txt'%k)),capture_output=True,text=True)
    rep=[l for l in r.stderr.split('\n') if any(s in l for s in ('DEGREPORT','SQREPORT','ZERO','SQRT','ANGLE','ODD','LATTICE','NESTED'))]
    h.write('%d %s run %d rc %d %.1fs %s\n'%(k,exe,P,r.returncode,time.time()-t,' | '.join(rep))); h.flush()
    if r.returncode: break
    runs.append(q)
  if len(runs)<RUNS: print(k,'a run stopped:',rep[-1:] ); fail=1; continue
  c=subprocess.run([sys.executable,os.path.join(HERE,'check.py'),tab,A]+runs,capture_output=True,text=True,
                   env=env({},MINRUNS=RUNS))   # check.py fails if it is given fewer than MINRUNS run dumps
  h.write('%d CHECK rc %d runs %d %s\n'%(k,c.returncode,len(runs),(c.stdout+c.stderr).strip()[-300:])); h.flush()
  print(k,'CHECK exit',c.returncode,c.stdout.strip()[:200]); sys.stdout.flush(); fail|=c.returncode
  if os.environ.get('CLEAN'):   # CLEAN=1: the dumps of this chart are deleted (they are needed only by plantall.sh)
    for q in [A]+runs: os.remove(q)
print('RESULT', 'all charts accepted' if not fail else 'FAILED'); sys.exit(fail)
