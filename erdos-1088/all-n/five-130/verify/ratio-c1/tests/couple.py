#!/usr/bin/env python3
# couple.py: two points that are different, but only s^5/128 apart (200 digits, from the definition).
#  y  = the point with |y1|=|yc|=2;  z = the point near (1,s) with |zy|=|z(-c)|=2-s;  q = the crossing |z(-c)|=2-s, |z1|=s.
#  y,z are possible together with A for every s; y,q are impossible: exactly the fives {0,c,-1,y,q} and {0,-c,-1,y,q} have ten different distances.
from decimal import Decimal as D, getcontext
from itertools import combinations
getcontext().prec=200
def rainbow(P):
    out=[]
    for F in combinations(sorted(P),5):
        d=sorted((P[a][0]-P[b][0])**2+(P[a][1]-P[b][1])**2 for a,b in combinations(F,2))
        m=min(d[i+1]-d[i] for i in range(9)); assert m<D('1e-150') or m>D('1e-60')
        if m>D('1e-60'): out.append(F)
    return out
bad=0
for s in ('1e-7','3.3e-6',str(D('0.37')/4096),str(D(1)/4096),'0.00371','0.01','0.0361'):
    s=D(s);c=1-s;r=2-s;H=(4-s*s/4).sqrt();y=(1-s/2,H)
    dx,dy=y[0]+c,H;L=(dx*dx+dy*dy).sqrt();k=(r*r-L*L/4).sqrt();z=((y[0]-c)/2+k*dy/L,H/2-k*dx/L)
    b=1-s*s/(2*(2-s));q=(b,(s*s-(b-1)**2).sqrt())
    A={'0':(D(0),D(0)),'c':(c,D(0)),'-c':(-c,D(0)),'1':(D(1),D(0)),'-1':(D(-1),D(0)),'y':y}
    R1=rainbow({**A,'z':z});R2=rainbow({**A,'z':q});f=(((z[0]-1)**2+z[1]**2).sqrt()-s)/s**5*128
    print('s=%.10g: (|z1|-s)*128/s^5 = %.6f; rainbow fives with z: %s, with q: %s'%(s,f,R1,[' '.join(x) for x in R2]))
    bad+=R1!=[] or sorted(map(set,R2),key=sorted)!=sorted([{'0','c','-1','y','z'},{'0','-c','-1','y','z'}],key=sorted) or not .9<f<1.2
print('COUPLE: wrong %d'%bad)
