# Exact isolated places and common curves (function analyse of off_line.py) for the 23 sets that sets.cpp leaves over. All coordinates are doubled. Writes curves_input.txt.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../five')
from off_line import analyse
out=[]
for l in open('sets_left.txt'):
    z=[int(x) for x in l.split(',')]; full,pts=analyse(z); out.append(' '.join(['P']+[str(2*x) for x in z])); out+=[' '.join(map(str,f)) for f in full]
    out+=['I %d %d %d %d'%(h.numerator,h.denominator,y.numerator,y.denominator) for h,y in sorted(pts)]; out.append('E')
open('curves_input.txt','w').write('\n'.join(out)+'\n'); n=out.count('E')
if n!=23: sys.exit('NOT CLOSED: number of sets')
print('CLOSED:',n,'sets written')
