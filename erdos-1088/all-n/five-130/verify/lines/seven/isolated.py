# isolated places for {0,...,6} that are on none of its common circles and lines (off.analyse is exact); writes iso.txt: u, v^2
import os,sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../five')
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
from off_line import analyse
f,p=analyse(list(range(7))); C={(z[1],z[2]) for z in f if z[0]=='C'}; L={z[1] for z in f if z[0]=='L'}
q=[(h,y) for h,y in sorted(p) if h not in L and not any((h-r)**2+y==d*d for r,d in C)]
print("common circles",len(C),"common lines",len(L),"isolated places",2*len(q))
open('iso.txt','w').write(''.join("%r %r\n"%(float(h)/2,float(y)/4) for h,y in q))

need((len(C),len(L),2*len(q),len(f))==(12,3,152,15),'counts')
print('CLOSED: 12 circles, 3 lines, 152 isolated places')
