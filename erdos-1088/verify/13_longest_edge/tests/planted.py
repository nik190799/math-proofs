# planted.py WORKDIR [variant]: the harness e2e.cpp and the unit tests of the search program with planted errors.  Every error must be noticed, except those of the list KNOWN, which the
# harness does not notice: centredisc is noticed by discs.py, own by the unit test, ybox by the test of positions; stale by the harness in some runs only; uncentre by none of these programs.
# D3 is noticed in about one of 50 to 150 boxes only, so it has 150 boxes and a seed of its own.
# Last line "RESULT as expected".
import sys, os, re, subprocess
D=os.path.dirname(os.path.abspath(__file__)); W=os.path.abspath(sys.argv[1]); os.makedirs(W,exist_ok=True); var=sys.argv[2:3]==['variant']; exec(open(D+'/plants.py').read()); ok=True
CC='g++ -O2 -march=native -ffp-contract=off -w'.split(); KNOWN={'centredisc','own','stale','ybox','uncentre'}
def harness(p,boxes,args,mode=0):
    b='%s/h_%s'%(W,p); q='none' if p=='wrongvec' else p
    if not os.path.exists(b): subprocess.run(['bash',D+'/mk_e2e.sh',b,q],env=dict(os.environ,**({'VARIANT':'1'} if var else {})),check=True)
    if p=='wrongvec': args=args+['WRONGVEC=1']
    l=subprocess.run(['timeout','300','sh',D+'/run_e2e.sh',b,'6' if p=='D3' else '5',str(boxes),str(mode)]+args,capture_output=True,text=True).stdout.strip().split('\n')[-1]
    m=re.search(r'boxes (\d+).*?lost (\d+); WRONGLY CLOSED (\d+)',l); return tuple(map(int,m.groups())) if m else None
def unit(name,src,flag,env):
    global ok
    t0=open(D+'/../'+src).read()
    for p,e in [('unchanged',[])]+list((UNIT if flag=='UNIT' else GEOT).items()):
        t=t0
        for a,b in e: assert t.count(a)==1; t=t.replace(a,b)
        f='%s/%s_%s'%(W,flag,p); open(f+'.cpp','w').write(t); subprocess.run(CC+['-D'+flag,'-o',f,f+'.cpp'],check=True)
        r=subprocess.run([f],env=dict(os.environ,**env),capture_output=True,text=True); good=(r.returncode==0)==(p=='unchanged'); ok&=good
        print(name,p,'exit',r.returncode,'ok ' if good else 'UNEXPECTED',r.stdout.strip().split('\n')[-1],flush=True)
if var: runs=[(0,['CH=4','PSUB=3','R15=1','TGT=11','TLP=.3','WIDE=1'])]; L=['none']+list(PV)
else: runs=[(0,[]),(10,[])]; L=['none']+[p for p in PL if p!='none']
for p in L:
    r=[]
    for m,a in runs:
        a=a+(['WIDE=1'] if p in('centre','centredisc') else []); r.append(harness(p,20 if var else 150 if p=='D3' else 50,a,m))
    seen=any(x and (x[1] or x[2]) for x in r); run=all(r); want=p!='none'; good=run and (seen==want or p in KNOWN); ok&=good
    print(p,'(boxes, points lost, wrongly closed)',r,'noticed' if seen else 'not noticed','' if good else 'UNEXPECTED',flush=True)
if var: unit('positions followed into the boxes of a partition:','edge_search_r.cpp','GEOT',dict(ORDER='2-96u',KLO='2',RHO='.02173913',SM='529.001',DC='6',UR='.0111',TGT='11',PSUB='12',R15='1',NOASK='1'))
else: unit('random graphs:','edge_search.cpp','UNIT',{'VC':'0'})
print('RESULT','as expected' if ok else 'NOT AS EXPECTED'); sys.exit(not ok)
