# Combines the runs of families.cpp. usage: check_families.py OUT12 OUT14 OUT13   (outputs for families.txt at 12, ends.txt at 14, m40.txt at 13)
# Every box left open at 12 must lie in one of the intervals of ends.txt or m40.txt, whose runs must be closed; the only special parameters left open must be the
# three at which the five points are mirror-symmetric: M35 at 1/5, M38 at 1/10, M40 at 1/8.
import sys,re
from fractions import Fraction as F
a,b,c=[open(x).read() for x in sys.argv[1:4]]; ok=True
for x in (b,c): ok&=x.rstrip().endswith('open 0 : CLOSED')
R={}
for fn in ('ends.txt','m40.txt'):
    for l in open(fn): w=l.split(); R[w[0]]=(F(int(w[12]),int(w[14])),F(int(w[13]),int(w[14])))
for n in R: ok&=bool(re.search('^'+n+' ',b+c,re.M))
names=re.findall(r'^(M\d+) special',a,re.M); ok&=names==['M%d'%i for i in range(43)]
sp=set(re.findall(r'special t=(\S+) of (\S+):',a)); print('special parameters open',sorted(sp)); ok&=sp=={('1/5','M35'),('1/10','M38'),('1/8','M40')}
for l in a.splitlines():
    m=re.match(r'(M\d+) special .* open (\d+)(.*)',l)
    if m and int(m[2]):                             # the open boxes are printed in increasing order: the first three and the last
        e=re.findall(r'\[([\d.]+),([\d.]+):',m[3]); lo,hi=F(e[0][0]),F(e[-1][1]); r=R.get(m[1]); u=F(2,10**9)
        inside=r is not None and r[0]<=lo-u and hi<=r[1]+u; print(m[1],'open',m[2],'boxes in',float(lo),float(hi),'inside the range of the second run:',inside); ok&=inside
print('RESULT','OK: at most 12 further points off the circle, 13 for M40 near 1/12, 14 next to the four ends' if ok else 'NOT CLOSED'); sys.exit(0 if ok else 1)
