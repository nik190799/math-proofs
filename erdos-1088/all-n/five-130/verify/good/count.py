# The final count: reads all part-*.txt in OUTDIR, checks that the strips, charts, corners and boxes cover everything, compares the numbers with the expected ones. usage: count.py OUTDIR WORKDIR
# A unit counts only if its line ends with the tag of the present programs. A unit that reached a time limit is open.
import sys,collections
from common import *
OUT,W=sys.argv[1],sys.argv[2];T=tag();bad=[];n=collections.Counter()
foreign=sum(1 for f in glob.glob(OUT+'/part-*.txt') for l in open(f) if not l.endswith(' '+T+'\n'))
ch={};co={};bx=set();go={};I=collections.defaultdict(set);cl=collections.Counter()
for l,q in lines(OUT,T):
    if q[1]=='chart':
        if q[2]=='closed' and q[3:5]==['goal','129'] and 'TIMEOUT' not in l: ch[q[0]]='closed'
        elif q[2]=='open' and q[3:5]==['goal','129'] and ch.get(q[0])!='closed': ch[q[0]]=l
    elif q[1]=='corner':
        if q[6:9]==['closed','goal','129'] and Q(float(q[4]))==DELTA: co.setdefault((q[0],int(q[2]),int(q[3])),set()).add(q[5])
    elif q[1]=='box':
        if q[6:9]==['closed','goal','129']: bx.add((q[0],)+tuple(Q(float(x)) for x in q[2:6]))
    elif q[1]=='golden':
        if q[7:10]==['closed','goal','129'] and Q(float(q[6]))==E0 and tuple(map(int,q[3:6]))==GOLD.get(q[0]): go.setdefault(q[0],set()).add(q[2])
    elif q[3]=='closed' and q[4]=='class' and q[5] in('G','N','V'): I[q[0]].add((Q(float(q[1])),Q(float(q[2])),q[5]))
# Part A
U=[l.split()[0] for l in open(W+'/charts.txt')]
if len(U)!=666 or len(set(U))!=666: bad.append('number of charts %d'%len(U))
for u in U:
    l=ch.get(u)
    if l is None: n['charts not run']+=1;bad.append('chart '+u+' not run');continue
    if l=='closed': n['charts closed']+=1;n['closed at once']+=1;continue
    B=boxes(l);ok=bool(B);w=set()
    for b in B or ():
        c=corner_of(b)
        if c and co.get((u,)+c,set())>=set(parts(c)): w.add('with a corner')
        elif in_gold(u,b) and go.get(u)=={'1','2','3'}: w.add('with an algebraic point')
        elif (u,)+b in bx: w.add('with single boxes')
        else: ok=False
    if ok:
        n['charts closed']+=1
        for x in w: n[x]+=1
    else: bad.append('chart '+u+' open')
# Part B
V=[l.split()[0] for l in open(W+'/units.txt')]
he=[u for u in V if u[0]!='S'];sp=[u for u in V if u[0]=='S']
if len(he)!=164 or len(sp)!=4 or len(set(V))!=168: bad.append('numbers of half edges, special sets: %d %d'%(len(he),len(sp)))
for u in V:
    x=Q(0)
    for a,b,c in sorted(I.get(u,())):
        if a>x: break
        x=max(x,b)
    if x>=1: n['half edges closed' if u[0]!='S' else 'special sets closed']+=1
    else: bad.append('%s open from s = %s'%(u,x))
for u in I:
    for a,b,c in I[u]: cl[c]+=1
for c in 'GNV': n['strips of class '+c]=cl[c]
S=strips()
EXP=dict([('charts closed',666),('closed at once',585),('with a corner',56),('with an algebraic point',9),('with single boxes',21),('half edges closed',164),('special sets closed',4)]+[('strips of class '+c,sum(1 for s in S if s[1]==c)) for c in 'GNV'])
same=True;INFO=('closed at once','with a corner','with an algebraic point','with single boxes')   # these four only describe the way in which the charts were closed
for k,v in EXP.items():
    f=n[k]==v;same&=f or k in INFO;print('%-28s %5d   expected %5d%s'%(k,n[k],v,'' if f else '   DIFFERENT'))
if foreign: print('lines of other program versions, not counted: %d'%foreign)
for x in bad[:20]: print('OPEN:',x)
if len(bad)>20: print('OPEN: and %d more'%(len(bad)-20))
if bad or not same: print('NOT CLOSED: %d open, programs %s'%(len(bad),T));sys.exit(1)
print('CLOSED: 666 charts, 164 half edges, 4 special sets, |S| <= 129 in all of them; programs '+T)
