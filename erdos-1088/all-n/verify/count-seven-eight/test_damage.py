# Optional, not part of run_all.sh: changes the certificates one number at a time and checks that certificate.py ends with exit code 1.   usage: test_damage.py DIR, where DIR contains the program models78 (the folder of a run of the group count78)
import sys,os,json,subprocess,tempfile
from fractions import Fraction as F
H=os.path.dirname(os.path.abspath(__file__)); bad=0
def case(title,name,part,change):
    global bad; z=json.load(open(H+'/%s.json'%name)); change(z)
    with tempfile.TemporaryDirectory() as d:
        json.dump(z,open(d+'/t.json','w')); r=subprocess.run([sys.executable,H+'/certificate.py',d+'/t.json',part],capture_output=True,text=True,cwd=sys.argv[1])
    l=(r.stdout.strip().splitlines() or ['no output'])[-1]; ok=r.returncode==1 and l.startswith('NOT CLOSED'); bad+=not ok; print('ok  ' if ok else 'BAD ',name+':',title,'| exit',r.returncode,'|',l,flush=True)
def bound(z): z['rooted'][0][3]-=1
def sqrtf(z): g=z['last'][-1]; g['sf']=[s*99//100 for s in g['sf']]
def negative(z): z['facts'][0][1]=-1
def p_lower(z): z['line'][0]=str(F(z['line'][0])*F(99,100))
def cap(z): z['on_line']-=1
def less(z): z['N']-=1
def twice(z): z['squares']['pair']['L']=[[2*a for a in r] for r in z['squares']['pair']['L']]
def b_large(z): z['last'][0]['sb']=2**15
for n in ('seven','eight'):
    case('one bound of Lemma 20 lowered by 1',n,'0',bound); case('a negative multiplier',n,'0',negative); case('p of Lemma 16 lowered by 1 per cent',n,'0',p_lower); case('another number of points on a line',n,'0',cap); case('another N',n,'0',less)
    case('the roots of one function f lowered by 1 per cent',n,'step',sqrtf); case('a matrix of the squares doubled',n,'0',twice)
case('b too large','eight','0',b_large)
print('ALL CHANGES NOTICED' if not bad else '%d CHANGES NOT NOTICED'%bad); sys.exit(bad>0)
