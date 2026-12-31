# The rooted facts of a certificate (Section 6.10) in words, one line each.   usage: facts.py seven.json (or eight.json)      compares the list with facts7.txt (facts8.txt)
import sys,os
from itertools import combinations
from collections import Counter
from certificate import largest,load,need,SIZE,ON
z=load(sys.argv[1]); n=z['n']; K=Counter(); out=[]
for q0,(sg,a,b,c,y) in enumerate(z['rooted'],1):
    s=SIZE[len(sg)]; cl={}
    for (i,j),x in zip(combinations(range(1,s+1),2),sg): cl.setdefault(x,[]).append('%d%d'%(i,j))
    def text(q):
        if q<64: return 'v on the bisector of p%dp%d'%((q>>3)+1,(q&7)+1)
        i,k=(q-64)>>4,(q-64)&15; return '|v p%d| = |p%sp%s|'%(i+1,cl[k][0][0],cl[k][0][1])
    kind='line' if b<0 and a<64 else 'circle' if b<0 else 'two lines' if b<64 else 'two circles' if a>=64 else 'line and circle'; n0={'line':ON[n][0],'circle':ON[n][1],'two lines':1}.get(kind,2); lab=n0-largest(n,sg,s,a,b); K[kind]+=1
    out.append('%3d [%s] %d points, equal distances: %s | %s%s | at most %d%s = %d | multiplier %.6f'%(q0,kind,s,'; '.join('='.join(v) for v in cl.values() if len(v)>1) or 'none',text(a),'' if b<0 else ' and '+text(b),n0,' - %d labelled'%lab if lab else '',c,y/2**z['unit_bits']))
    need(c==max(0,n0-lab),'bound')
print('\n'.join(out)); print(dict(sorted(K.items())))
ok=open(os.path.dirname(os.path.abspath(__file__))+'/facts%d.txt'%n).read()=='\n'.join(out)+'\n'; print('CLOSED: the list facts%d.txt, %d facts'%(n,len(out)) if ok else 'NOT CLOSED: facts%d.txt is another list'%n); sys.exit(not ok)
