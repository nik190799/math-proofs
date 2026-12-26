# Checks the maxima stated in Claims C2, C3, C6, C7, C8 from the outputs of joint. usage: check.py PART (in the work directory). Exit 0 iff all hold.
import sys
def rd(f):
    S=[];G=[]
    for l in open(f):
        if 'total=' not in l: continue
        d=dict(x.split('=') for x in l.split()[1:]); lab=l.split()[0]; t=int(d['total']); pc=t-int(d['full'])+int(d['pair'])
        (S if lab[0]!='G' else G).append((lab,t,pc,int(d['free'])))
    return S,G
lim={'lines':{'S':(11,9),'B':(11,9),'A_noaxis':(10,12)},
     'free':{k:(11,11) for k in ['F0124:4:3','F0124:4:1','F0124:1:1','F0124:1:3','X0124:5']}|{k:(12,12) for k in ['X0123:3','F0123:0:1','F0123:0:2','F0123:0:3']},
     'mirror':{'Q1':(12,11),'Q2':(8,6),'Q3':(12,11),'Q4':(8,6),'Q5':(7,6),'AP':(12,9),'T3':(12,9),'PI':(12,9),'TW':(12,9),'SX':(12,9),'M:a':(10,7),'M:b':(10,7),'N:a':(9,7),'N:b':(9,7)},
     'curve':{'CE6':(12,9)},
     'plane':{'p':(10,10)}}
bad=0
for k,(ms,mg) in lim[sys.argv[1]].items():
    S,G=rd(k+'.out')
    if k=='p': S=[x for x in S if float(x[0].split(':')[2])>=1e-12]   # points on a special line belong to the families
    a=max(x[1] for x in S); b=max([x[2] for x in G] or [0])
    if a>ms or b>mg: bad+=1; print('FAILED',k,a,b)
    if k=='A_noaxis':   # off the axis: at most 4 further points except t = sqrt5-2 (6) and the rigid t = 1/3
        for lab,t,pc,fr in S:
            if t>8 and not (lab.startswith('S:0.2360679') or lab.startswith('S:0.333333')): bad+=1; print('FAILED',lab,t)
    okfree={'CE6':('S:0.0833',),'T3':('S:0.1 ','S:0.3 ','S:0.125 ','S:0.375 '),'PI':('S:0.125 ','S:0.375 '),'B':('S:0.25 ','S:0.333','S:0.666'),'A_noaxis':('S:','G:')}.get(k,())
    for lab,t,pc,fr in S+G:   # free conditions occur only at the shapes named in the text; for CE6 the axis is always free
        if fr and not any((lab+' ').startswith(o) for o in okfree) and not (k=='CE6' and fr==1): bad+=1; print('FAILED free',k,lab)
    print(k,'special values',len(S),'largest joint bound',a,'| generic intervals',len(G),'largest pair bound',b)
if sys.argv[1]=='curve':   # Claim C14(ii): the generic intervals next to phi = 60 degrees (1/6 of a turn): special values next to it, pair bound
    S,G=rd('CE6.out'); v=lambda l: float(l.split(':')[1]); a=max(v(x[0]) for x in S if v(x[0])<.16666); b=min(v(x[0]) for x in S if v(x[0])>.16667)
    g=[x for x in G if a<v(x[0])<b]; print('phi in (%.3f, 60) and (60, %.3f) degrees: at most %d points off the axis'%(360*a,360*b,max(x[2] for x in g)-5))
    if len(g)!=2 or 360*a>48.31 or 360*b<72.77 or max(x[2] for x in g)!=9: bad+=1; print('FAILED curve')
if sys.argv[1]=='lines':
    for l in open('rigid.out'):
        t=int(l.split('total=')[1].split()[0]); 
        if t>{'L01234':11,'L0123':10}.get(l.split()[0],9): bad+=1; print('FAILED',l)
    if 'generic off-axis clique: pair 8 triple 4' not in open('A.ev.log').read(): bad+=1; print('FAILED generic A')
print('RESULT', 'OK' if not bad else 'FAILED', sys.argv[1]); sys.exit(1 if bad else 0)
