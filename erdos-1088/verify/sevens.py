# Section 7: positions of the ordered list closed with patterns of seven points. usage: sevens.py LIST OUTDIR SEARCH GROW patterns...
# columns of the start pattern -> classes under its symmetries -> exact verdict -> rigid ones extended with GROW -> search with the columns that are left
import sys,os,subprocess,hashlib
import core
from core import *
from shapes import lines
from stab import stab,canon
from judge import bad
LIST,O,SEARCH,G=sys.argv[1:5]; os.makedirs(O,exist_ok=True); S=Sing(); core.XLIM=60
order=[l.split()[0] for l in open(LIST)]
def stamp7(d):                                 # check sum of the programs that the result depends on
    h=hashlib.sha256()
    for f in('core.py','shapes.py','judge.py','grow.cpp','stab.py','sevens.py','search.cpp'): h.update(open(d+'/'+f,'rb').read())
    return h.hexdigest()[:24]
STAMP=stamp7(os.path.dirname(os.path.abspath(__file__)))
def nbad(out):                                 # number of shapes without the bound 12 in the statistics printed by GROW
    b=0
    for l in out.split('\n')[1:]:
        if ' : ' in l:
            k,c=l.rsplit(' : ',1); m=re.fullmatch(r'(UNCERT )?max (\d+)',k.strip()); b+=int(c)*(not m or int(m[2])>12)
    return b
def run(a,**k):
    r=subprocess.run(a,capture_output=True,text=True,**k)
    if r.returncode: raise SystemExit('%s: %s'%(a,r.stderr[-300:]))
    return r.stdout
for q in sys.argv[5:]:
    o='%s/%s.done'%(O,q)
    if os.path.exists(o): continue
    pos=str(order.index(q)); W=run([SEARCH,LIST,'13','cols',pos]).split(); assert W and all(w[:15]==q and len(w)==21 for w in W)
    St=stab(q); cl={}; t=time.time(); n=Counter(); keep=set(); L=[]
    for w in W: cl.setdefault(canon(w,St),[]).append(w)
    for k in cl:
        r=decide(S,k,FAST); r['p']=k
        if r['v'] in 'PT': keep.add(k); n['undecided']+=1
        elif r['v']=='Z' and r['nrx']: L+=lines(r); n['rigid']+=1
        else: n['empty']+=1
    open(o+'.in','w').writelines(L); out=run([G,o+'.in',o+'.grow'])
    if int(re.search(r': shapes (\d+)',out)[1])!=len(L): raise SystemExit('shapes lost')
    B=[l.split()[0] for l in open(o+'.grow') if bad(l)]; unc=set(B); keep|=unc
    if len(B)!=nbad(out): raise SystemExit('output of grow incomplete')
    open(o+'.filter','w').write('\n'.join(w[15:] for k in keep for w in cl[k])+'\nEND\n')
    r=run([SEARCH,LIST,'13','one',pos,'3600'],env=dict(os.environ,FILT=o+'.filter'))
    print(q,'columns',len(W),'classes',len(cl),dict(n),'shapes',len(L),'without bound',len(unc),'classes kept',len(keep),'|',r.strip().split('\n')[-1][:90],'| %.0f s'%(time.time()-t),flush=True)
    if r.strip().split('\n')[-1].split()[2]=='C': open(o,'w').write(r.rstrip('\n')+'\n# seven %s columns %d classes %d empty %d rigid %d undecided %d shapes %d kept %d\n'%(STAMP,len(W),len(cl),n['empty'],n['rigid'],n['undecided'],len(L),len(keep))); [os.remove(o+x) for x in('.in','.grow','.filter')]
S.kill()
