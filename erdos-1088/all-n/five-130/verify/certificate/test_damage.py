# Damaged inputs must be refused.   usage: test_damage.py cert.json FOLDER      FOLDER: with the program evaluate and classes.bin; the input files are written to a subfolder
# (1) 9 pairs at a line with 6 points: Lemma 16 fails. (2) The constant c of a rooted inequality made smaller by 1: refused by certificate.py and by third.py.
# (3) The inequality (F2), a true inequality, with 0.7 times its multiplier: V(H) <= theta for some model, the contradiction is lost. The same certificate for N = 129: lost as well.
import sys,os,json,copy,subprocess
from certificate import numbers
H=os.path.dirname(os.path.abspath(__file__)); z=json.load(open(sys.argv[1])); W=os.path.abspath(sys.argv[2]); D=W+'/damage'; os.makedirs(D,exist_ok=True); bad=0
def third(c,*a): json.dump(c,open(D+'/c.json','w')); r=subprocess.run([sys.executable,H+'/third.py',D+'/c.json',D,*a],capture_output=True,text=True); return r.returncode,(r.stdout+r.stderr).strip().splitlines()[-1]
def check(name,refused,text):
    global bad
    print('%s: %s (%s)'%(name,'refused' if refused else 'ACCEPTED',text),flush=True); bad+=not refused
r=third(z,'K6=9'); check('9 pairs at a line with 6 points',r[0]!=0 and 'Lemma 16' in r[1],r[1])
for q in (0,7,17):
    c=copy.deepcopy(z); c['rooted'][q][3]-=1; r=third(c); check('constant of the rooted inequality %d'%(q+1),r[0]!=0 and 'Lemma 20' in r[1],r[1])
    try: numbers(c,130); ok=False
    except AssertionError: ok=True
    check('the same in certificate.py',ok,'assertion')
for name,a in (('multiplier of F2 times 0.7',('fact=1,0.7','force=1')),('N = 129',('N=129',))):
    r=third(z,*a); assert r[0]==0,r; e=subprocess.run([W+'/evaluate',D,W+'/classes.bin'],capture_output=True,text=True); l=e.stdout.strip().splitlines(); check(name,e.returncode!=0 and l[-1].startswith('NOT CLOSED') and 'V <= theta: 0;' not in l[0],l[0][:120])
print('CLOSED: every damaged input is refused' if not bad else 'NOT CLOSED: a damaged input was accepted'); sys.exit(bad>0)
