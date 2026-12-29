# joins all results and checks that nothing is missing. usage: join.py SIXES TABLE JUDGEDIR LIST RESULTS...
# RESULTS: folders with files of search (p*.txt) or sevens.py (*.done), all made with LIST
import sys,os,glob,re,json,lzma,hashlib
from collections import Counter
sixes,table,jd,lst=sys.argv[1:5]
def fail(*a): print('NOT COMPLETE:',*a); raise SystemExit(1)
part={}
for l in open(sixes):
    w=l.split(); p=w[0]; k=int(w[1]); part[p]='H' if int(w[4])+int(w[5]) else 'A' if int(w[2]) and k<=7 else 'B' if k<=7 else 'C'   # C: not judged (8 colours or more)
n=Counter(part.values()); print('patterns',len(part),dict(n))
if (n['H'],n['A'],n['B'],n['C'])!=(5601,216357,314132,25342): fail('numbers of Lemma 3')
T=[l.split() for l in lzma.open(table,'rt')]
if any(len(w)!=5 or w[1] not in ('E','Z','P') or (w[1]!='Z' and int(w[2])) for w in T): fail('the table has an unknown verdict')
V={w[0]:(w[1],int(w[2])) for w in T}
if len(V)!=len(T) or set(V)!={p for p in part if part[p]!='C'}: fail('the table does not list every judged pattern exactly once')
F=[json.loads(open(f).read()) for f in glob.glob(jd+'/*.txt')]; K={r['of'] for r in F}
h=hashlib.sha256()
for w in T: h.update((' '.join(w)+'\n').encode())
for f in('core.py','shapes.py','judge.py','grow.cpp'): h.update(open(os.path.dirname(os.path.abspath(__file__))+'/'+f,'rb').read())
if {r['stamp'] for r in F}!={h.hexdigest()[:24]}: fail('pieces of judge.py made with another table or program')
if len(K)!=1 or sorted(r['piece'] for r in F)!=list(range(*K)): fail('pieces of judge.py')
K=K.pop(); keep=set(); shapes=0; mx=Counter()
for r in F:
    X=T[r['piece']::K]; c=Counter(w[1] for w in X); rig=sum(int(w[2])>0 for w in X)
    if (r['lines'],r['E'],r['Z'],r['P'],r['rigid'])!=(len(X),c['E'],c['Z'],c['P'],rig) or sum(r['max'].values())!=r['shapes'] or r['shapes']<rig: fail('piece',r['piece'])
    b=0                                        # shapes without the bound 12 by the statistics of grow
    for k,c in r['max'].items():
        m=re.fullmatch(r'(UNCERT )?max (\d+)',k); b+=c*(not m or int(m[2])>12)
    if (b>0)!=(len(r['keep'])>0) or len(r['keep'])>b: fail('piece',r['piece'],'shapes without bound and patterns kept do not agree')
    if not set(r['keep'])<={w[0] for w in X}: fail('piece',r['piece'])
    keep|=set(r['keep']); shapes+=r['shapes']; mx.update(r['max'])
for q in 'HAB':
    c=Counter('undecided' if V[p][0]=='P' else 'rigid' if V[p][1] else 'empty' for p in V if part[p]==q); print(q,dict(c),'rigid without the bound 12:',sum(part[p]==q for p in keep))
print('shapes',shapes,dict(sorted(mx.items())))
need={p for p in part if part[p]=='C'}|{p for p in V if V[p][0]=='P'}|keep
L=[l.split()[0] for l in open(lst)]
if len(set(L))!=len(L) or not need<=set(L): fail('list: repeated or missing patterns',len(need-set(L)))
print('allowed patterns',len(need),'list',len(L))
def fnv(X):
    h=14695981039346656037
    for x in X:
        for c in (x+'\n').encode(): h=((h^c)*1099511628211)&(2**64-1)
    return '%016x'%h
H=fnv(L); done={}; n7=c7=s7=0
h=hashlib.sha256()
for f in('core.py','shapes.py','judge.py','grow.cpp','stab.py','sevens.py','search.cpp'): h.update(open(os.path.dirname(os.path.abspath(__file__))+'/'+f,'rb').read())
for d in sys.argv[5:]:
    c0=len(done)
    for f in glob.glob(d+'/p*.txt')+glob.glob(d+'/*.done'):
        Z=open(f).read().split('\n'); m=re.match(r'# list [0-9a-f]{16} order ([0-9a-f]{16}) N (\d+) n (\d+)',Z[0])
        if not m or m[1]!=H or int(m[2])!=len(L) or m[3]!='13': fail(f,'belongs to another list or another number of points:',Z[0][:80])
        if ('filter' in Z[0])!=f.endswith('.done'): fail(f,'filter')
        if f.endswith('.done'):
            m=[re.match(r'# seven (\w+) columns (\d+) classes (\d+) empty (\d+) rigid (\d+) undecided (\d+) shapes (\d+)',l) for l in Z]; m=[x for x in m if x]
            if len(m)!=1 or m[0][1]!=h.hexdigest()[:24]: fail(f,'made with another program')
            v=[int(x) for x in m[0].groups()[1:]]
            if v[1]!=v[2]+v[3]+v[4] or v[5]<v[3]: fail(f,'numbers')
            n7+=1; c7+=v[1]; s7+=v[5]
        for l in Z[1:]:
            w=l.split()
            if len(w)>3 and w[0].isdigit():
                if L[int(w[0])]!=w[1]: fail(f,l[:60])
                if w[2]=='C': done[w[1]]=f
                elif w[2]=='O': fail('a colouring was found',f,l[:200])
    print(d,'positions closed',len(done)-c0)
print('positions closed with seven points',n7,'classes',c7,'shapes',s7)
op=[i for i,p in enumerate(L) if p not in done]
if op: fail(len(op),'positions open',op[:20])
print('ALL CLOSED: no set of 13 points')
