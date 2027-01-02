# The final count (count.py) on artificial lists of results: a complete list must be accepted, damaged lists must be refused. usage: count_test.py WORKDIR (with charts.txt, units.txt, units.log)
import sys,os,subprocess,tempfile,shutil
H=os.path.dirname(os.path.abspath(__file__))+'/..';sys.path.insert(0,H);sys.dont_write_bytecode=True
from common import *
W=sys.argv[1];T=tag();L=[]
exp={k:int(v) for k,v in re.findall(r"\('([a-z ]+)',(\d+)\)",open(H+'/count.py').read())}
U=[l.split()[0] for l in open(W+'/charts.txt')];nc,ng,nb=exp['with a corner'],exp['with an algebraic point'],exp['with single boxes'];no=666-exp['closed at once']
opens=list(GOLD)+[u for u in U if u not in GOLD][:no-ng];op=set(opens)
import math
def box(f): return ' '.join('%.17g'%float(x) for x in f)
for u in U:
    if u not in op: L.append(u+' chart closed goal 129 tests 1 time 1 max 129 caps 46 fours 4');continue
    k=opens.index(u);B=[]
    if u in GOLD:
        a,b,c=GOLD[u];r=(-b+math.sqrt(b*b-4*a*c))/(2*a);x=Q(math.floor(r*8192),8192);B.append((x,x+Q(1,8192),Q(0),Q(1,8192)));L+=['%s golden %d %d %d %d %.17g closed goal 129 tests 1 time 1'%(u,i,a,b,c,float(E0)) for i in(1,2,3)]
    if k>=no-nc: c=CORNERS[k%3];e=Q(1,8192);B.append((1-e if c[0] else Q(0),Q(1) if c[0] else e,1-e if c[1] else Q(0),Q(1) if c[1] else e));L+=['%s corner %d %d %.17g %s closed goal 129 tests 1 time 1 max 1'%(u,c[0],c[1],float(DELTA),p) for p in parts(c)]
    if (k-ng)%no<nb: b=(Q(1,2),Q(1,2)+Q(1,8192),Q(1,2),Q(1,2)+Q(1,8192));B.append(b);L.append('%s box %s closed goal 129 tests 1 time 1'%(u,box(b)))
    L.append('%s chart open goal 129 tests 1 time 1 max 129 caps 46 fours 4'%u+''.join(' [%s n=1 w=0]'%box(b) for b in B))
L+=['%s %.17g %.17g closed class %s boxes 1 fixv 0 tasks 0 time 1'%(u,a,b,c) for u,c,a,b,t in strips()]
def run(M,tags=None):
    d=tempfile.mkdtemp(dir=W)
    try:
        open(d+'/part-1-of-2.txt','w').writelines(l+' '+(T if i!=tags else 'g000000000000')+'\n' for i,l in enumerate(M) if i%2==0)
        open(d+'/part-2-of-2.txt','w').writelines(l+' '+(T if i!=tags else 'g000000000000')+'\n' for i,l in enumerate(M) if i%2==1)
        p=subprocess.run([sys.executable,H+'/count.py',d,W],stdout=subprocess.PIPE,text=True);return p.returncode==0 and p.stdout.rstrip().split('\n')[-1].startswith('CLOSED:'),p.stdout
    finally: shutil.rmtree(d)
ok,t=run(L);bad=0
if not ok: print(t);bad+=1
def idx(f): return next(i for i,l in enumerate(L) if f(l))
def without(i): return L[:i]+L[i+1:]
def repl(i,a,b): assert a in L[i];return L[:i]+[L[i].replace(a,b,1)]+L[i+1:]
st=idx(lambda l:l.startswith('I16.0- ') and ' class V ' in l)+5;s1=idx(lambda l:' corner 1 0 ' in l and ' 1+0+1 ' in l);op1=idx(lambda l:' chart open ' in l);c1=idx(lambda l:' chart closed ' in l)
D={'one strip missing':without(st),'one strip open':repl(st,' closed ',' open '),'one chart missing':without(c1),'one chart out of time':repl(op1,' [',' TIMEOUT ['),'segment s=1 of a corner missing':without(s1),
 'one part of an algebraic point open':repl(idx(lambda l:' golden 3 ' in l),' closed ',' open '),'one box missing':without(idx(lambda l:' box ' in l)),'box outside the corner':repl(s1+1 if ' chart open ' in L[s1+1] else idx(lambda l:' chart open ' in l and '[0 ' in l),'[','[0.25 0.2501220703125 0 0.0001220703125 n=1 w=0] ['),'goal 130':repl(c1,'goal 129','goal 130'),'option T':repl(st,'class V','class T')}
for k,M in D.items():
    a,_=run(M);bad+=a;print('  %s: %s'%(k,'ACCEPTED' if a else 'refused'))
a,_=run(L,st);bad+=a;print('  one line of another program version: %s'%('ACCEPTED' if a else 'refused'))
print('COUNT: complete list %s, damaged lists %d, wrong %d'%('accepted' if ok else 'REFUSED',len(D)+1,bad))
