# Second program for the lists of circle pairs: built from the definition, compared with first/names?.txt. positions A+B*t in units of L (exact Fractions)
import itertools,sys
from fractions import Fraction as F
from itertools import combinations as C
import os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','first','')
POS={0:[(F(0),F(0)),(F(1,2),F(-1,2)),(F(1,2),F(1,2)),(F(1),F(0))],1:[(F(0),F(0)),(F(0),F(1)),(F(1,2),F(0)),(F(1),F(0))],2:[(F(0),F(0)),(F(0),F(1)),(F(0),F(2)),(F(1),F(0))]}
def build(n):
    P=POS[n]; gp=lambda i,j:(P[max(i,j)][0]-P[min(i,j)][0],P[max(i,j)][1]-P[min(i,j)][1])  # points sorted, so gap>0 for small t
    tri=[T for T in C(range(4),3) if len({gp(*e) for e in C(T,2)})==3]
    cov={}
    for i in range(4):
        for g in {gp(*e) for e in C(range(4),2)}:
            s=frozenset(T for T in tri if i in T and g in {gp(*e) for e in C(T,2)})
            if s: cov[i,g]=s
    full=frozenset(tri); assert not any(s==full for s in cov.values())
    out={}
    for c,d in C(sorted(cov),2):
        if c[0]==d[0] or c[1]==d[1]: continue
        two=cov[c]|cov[d]==full
        # every valid circle set containing c,d (one per centre, gaps distinct), minimal completions
        oth=[x for x in cov if x[0] not in(c[0],d[0])]
        singles={frozenset([x]) for x in oth if cov[c]|cov[d]|cov[x]==full}
        dbl={frozenset(q) for q in C(oth,2) if q[0][0]!=q[1][0] and cov[c]|cov[d]|cov[q[0]]|cov[q[1]]==full and not any(frozenset([x]) in singles for x in q)}
        if not(two or singles or dbl): continue
        sh=[(P[c[0]][0]+a*c[1][0],P[c[0]][1]+a*c[1][1]) for a in(1,-1) for b in(1,-1) if all(P[c[0]][k]+a*c[1][k]==P[d[0]][k]+b*d[1][k] for k in(0,1))]
        assert len(sh)<=1
        out[frozenset([c,d])]=(sh[0] if sh else None,two,frozenset() if two else frozenset(singles|dbl))
    return P,tri,cov,out
def read(n):
    it=iter(open(D+'names%d.txt'%n).read().split()); nx=lambda:next(it); fr=lambda:F(float(nx())).limit_denominator(100)
    P=[(fr(),fr()) for _ in range(4)]; G=[(fr(),fr()) for _ in range(int(nx()))]; order=[];out={}
    for _ in range(int(nx())):
        c=(int(nx()),G[int(nx())]); d=(int(nx()),G[int(nx())]); r=nx();q=(fr(),fr()); two=nx()=='1'
        comp=set()
        for _ in range(int(nx())): comp.add(frozenset((int(nx()),G[int(nx())]) for _ in range(int(nx()))))
        k=frozenset([c,d]); assert k not in out; out[k]=(q if r=='1' else None,two,frozenset(comp)); order.append(k)
    return P,G,out,order
if __name__=='__main__':
    for n in range(3):
        P,tri,cov,o=build(n); P2,G,o2,_=read(n); assert P==P2 and o==o2
        print('fam',n,'scalene triples',len(tri),'circles',len(cov),'pairs own',len(o),'file',len(o2),'IDENTICAL' if o==o2 else 'DIFF %d'%sum(o.get(k)!=o2.get(k) for k in set(o)|set(o2)),'two-cover',sum(v[1] for v in o.values()),'rational',sum(v[0] is not None for v in o.values()),
          'comps with own gap (vacuous, harmless)',sum(any(x[1] in {y[1] for y in k} for q in v[2] for x in q) for k,v in o.items()))
