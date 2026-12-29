# One-parameter types of 7 points on a line (part i of m): bound for the points off the line at non-special parameters, and the special integer sets (Lemma 14).
# usage: seven_types.py out7.txt i m   (out7.txt = output of  line 7)
import os,sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../five')
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
from off_line import family,rat,param,parse
import hashlib; need(hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest()=='b3a4a4d22ef9cb9f9ac8af82a65a077c0c7f7135437900656cac11552cb3e69d','list')
i,m=int(sys.argv[2]),int(sys.argv[3]); L=[l for l in open(sys.argv[1]) if l.startswith('G mode1') and l.count('(')==7]; need(len(L)==201,'number of types')
for k,l in enumerate(L):
    if k%m!=i: continue
    zs,fu,g,b=family(param(*parse(l))); need(fu==0,'common curve')
    print('T',k,max(rat[-1],2*(g+b[1])),*[','.join(map(str,z)) for z in sorted(zs)],flush=True)
print('DONE')
