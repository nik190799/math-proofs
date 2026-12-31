# The rooted facts of the certificate (Section 6.7) in words, one line each.   usage: facts.py cert.json      compares the list with facts.txt
import sys,os,json
from itertools import combinations
from collections import Counter
from certificate import largest,SIZE
z=json.load(open(sys.argv[1])); K=Counter(); out=[]
for n,(sg,a,b,c,y) in enumerate(z['rooted'],1):
    s=SIZE[len(sg)]; cl={}
    for (i,j),x in zip(combinations(range(1,s+1),2),sg): cl.setdefault(x,[]).append('%d%d'%(i,j))
    def text(q):
        if q<64: return 'v on the bisector of p%dp%d'%((q>>3)+1,(q&7)+1)
        i,k=(q-64)>>4,(q-64)&15; return '|v p%d| = |p%sp%s|'%(i+1,cl[k][0][0],cl[k][0][1])
    kind='line' if b<0 and a<64 else 'circle' if b<0 else 'two lines' if b<64 else 'two circles' if a>=64 else 'line and circle'; n0={'line':10,'circle':34,'two lines':1}.get(kind,2); lab=n0-largest(sg,s,a,b); K[kind]+=1
    out.append('%3d [%s] %d points, equal distances: %s | %s%s | at most %d%s = %d | multiplier %.4f'%(n,kind,s,'; '.join('='.join(v) for v in cl.values() if len(v)>1) or 'none',text(a),'' if b<0 else ' and '+text(b),n0,' - %d labelled'%lab if lab else '',c,y/2**z['unit_bits']))
    assert c==max(0,n0-lab)
print('\n'.join(out)); print(dict(sorted(K.items())))
ok=open(os.path.dirname(os.path.abspath(__file__))+'/facts.txt').read()=='\n'.join(out)+'\n'; print('CLOSED: the list facts.txt, %d facts'%len(out) if ok else 'NOT CLOSED: facts.txt is another list'); sys.exit(not ok)
