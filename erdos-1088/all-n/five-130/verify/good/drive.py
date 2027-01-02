# Runs the jobs of one share. usage: drive.py OUTDIR WORKDIR J K M   (called by run.sh; WORKDIR holds the compiled programs, charts.txt, units.txt)
import sys,os,subprocess,threading,tempfile,time
from common import *
OUT,W,J,K,M=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);T=tag();F='%s/part-%d-of-%d.txt'%(OUT,K,M)
if os.path.exists(F) and not open(F).read().endswith('\n'): open(F,'a').write('\n')
lock=threading.Lock()
# --- the jobs: (expected seconds, kind, data); the same list on every machine
charts=[l.split()[0] for l in open(W+'/charts.txt')]
jobs=[]
for i in range(0,len(charts),37): jobs.append((70.,'A',charts[i:i+37]))
jobs.append((10.,'golden',None))
S=strips();i=0
while i<len(S):
    j=i;t=0
    while j<len(S) and S[j][:2]==S[i][:2] and (j==i or t+S[j][4]<=60): t+=S[j][4];j+=1
    jobs.append((t+.2,'B',S[i:j]));i=j
# --- shares: longest job first, to the share with the least work so far
load=[0.]*M;mine=[]
for n in sorted(range(len(jobs)),key=lambda n:(-jobs[n][0],n)):
    k=min(range(M),key=lambda k:(load[k],k));load[k]+=jobs[n][0]
    if k==K-1: mine.append(jobs[n])
if os.environ.get('SAMPLE'):   # only a part of the jobs, for a trial: SAMPLE=seed,fraction[,A|B]
    import random
    sd,fr,*pt=os.environ['SAMPLE'].split(',');R=random.Random(int(sd));mine=[x for x in mine if R.random()<float(fr) and (not pt or (pt[0]=='B')==(x[1]=='B'))]
done={};st=set()
for l,q in lines(OUT,T):
    if q[1]=='chart': done[q[0]]=l
    elif q[3]=='closed': st.add((q[0],Q(float(q[1])),Q(float(q[2]))))
    elif q[1]=='golden' and q[7]=='closed': st.add((q[0],q[2]))
def put(s):
    with lock:
        f=open(F,'a');f.write(s);f.flush();f.close()
def call(*a):
    r=subprocess.run([str(x) for x in a],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if r.returncode not in(0,1) or 'TOO LARGE' in r.stdout: print('program stopped:',a[:1],r.stdout[:300],flush=True)
def partA(names):
    for u in names:
        t=tempfile.NamedTemporaryFile(dir=W,delete=False).name
        call(W+'/chart',129,W+'/charts.txt',t,20000,u);l=open(t).read()
        B=None
        if ' chart open ' in l: B=boxes(l)
        if B:
            for c in CORNERS:
                if any(corner_of(b)==c for b in B): call(W+'/corner',129,W+'/charts.txt',t,u,c[0],c[1],'%.17g'%float(DELTA),20000)
            R=[b for b in B if not corner_of(b) and not in_gold(u,b)]
            if R:
                open(t+'.b','w').writelines('%s %.17g %.17g %.17g %.17g\n'%((u,)+tuple(map(float,b))) for b in R);call(W+'/box',129,W+'/charts.txt',t+'.b',t);os.remove(t+'.b')
        put(open(t).read());os.remove(t)      # all lines of a chart are written at once
def run(x):
    kind,d=x[1:]
    if kind=='A': partA([u for u in d if u not in done])
    elif kind=='golden':
        if len([1 for x in st if len(x)==2])<27:
            t=tempfile.NamedTemporaryFile(dir=W,delete=False).name;call(W+'/golden',129,W+'/charts.txt',t);put(open(t).read());os.remove(t)
    else:
        d=[x for x in d if (x[0],x[2],x[3]) not in st]
        if not d: return
        t=tempfile.NamedTemporaryFile('w',dir=W,delete=False);t.writelines('%s %.17g %.17g\n'%(x[0],float(x[2]),float(x[3])) for x in d);t.close()
        call(W+'/line',W+'/units.txt',t.name,F,d[0][1]);os.remove(t.name)
todo=list(enumerate(mine));t0=time.time()
def worker():
    while 1:
        with lock:
            if not todo: return
            n,x=todo.pop(0)
        run(x)
        if (n+1)%20==0: print('job %d of %d, %.0f s'%(n+1,len(mine),time.time()-t0),flush=True)
print('share %d of %d: %d jobs, about %.0f CPU seconds; programs %s'%(K,M,len(mine),sum(x[0] for x in mine),T),flush=True)
th=[threading.Thread(target=worker) for _ in range(J)];[x.start() for x in th];[x.join() for x in th]
