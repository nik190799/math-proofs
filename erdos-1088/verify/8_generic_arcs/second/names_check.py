# Second program for the name lists first/names?.txt: both parts (pairs of circles; a bisector that is not free with one circle) are built
# from the definition, independently of first/names.py, and compared with the files.  Positions A+B*t in units of L (exact Fractions).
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
def build_bis(n,tri):
    """names of points on the bisector of p_i p_j: the bisector line through O is free if it bisects two pairs; otherwise the circles
    (k,g), k in a scalene triple T not containing both i and j, g a gap of T, with (j,g) identified with (i,g), and the name is a circle
    that serves all these triples alone (two=True) or with one more circle of another centre and another gap (the set comp)."""
    P=POS[n]; gp=lambda i,j:(P[max(i,j)][0]-P[min(i,j)][0],P[max(i,j)][1]-P[min(i,j)][1])
    gaps=lambda T:{gp(*e) for e in C(T,2)}
    mid=lambda i,j:(P[i][0]+P[j][0],P[i][1]+P[j][1])           # twice the angle of the bisector, as a form A+B*t
    free=[]; out={}
    for i,j in C(range(4),2):
        if any(mid(i,j)==mid(k,l) for k,l in C(range(4),2) if (k,l)!=(i,j)): free.append((i,j)); continue
        R=frozenset(T for T in tri if not(i in T and j in T)); assert R
        canon=lambda k:i if k==j else k
        cov={}
        for T in R:
            for k in T:
                for g in gaps(T): cov.setdefault((canon(k),g),set()).add(T)
        for c,v in cov.items():
            two=frozenset(v)==R
            comp=frozenset() if two else frozenset(d for d,w in cov.items() if d[0]!=c[0] and d[1]!=c[1] and frozenset(v|w)==R)
            if not two and not comp: continue
            onp=[q for q in range(4) if (2*P[q][0],2*P[q][1])==mid(i,j)]
            rat=bool(onp) and c[0]!=onp[0] and gp(onp[0],c[0])==c[1]
            out[(i,j,c)]=(two,comp,rat)
    return free,out
def read(n):
    it=iter(open(D+'names%d.txt'%n).read().split()); nx=lambda:next(it); fr=lambda:F(float(nx())).limit_denominator(100)
    P=[(fr(),fr()) for _ in range(4)]; G=[(fr(),fr()) for _ in range(int(nx()))]; order=[];out={};bis={}
    for _ in range(int(nx())):
        c=(int(nx()),G[int(nx())]); d=(int(nx()),G[int(nx())]); r=nx();q=(fr(),fr()); two=nx()=='1'
        comp=set()
        for _ in range(int(nx())): comp.add(frozenset((int(nx()),G[int(nx())]) for _ in range(int(nx()))))
        i,j=int(nx()),int(nx())
        if i<0:
            k=frozenset([c,d]); assert k not in out and not bis; out[k]=(q if r=='1' else None,two,frozenset(comp)); order.append(k)
        else:
            assert c[1]==d[1] and d[0]==(j if c[0]==i else c[0]) and all(len(x)==1 for x in comp)
            key=(i,j,c); assert key not in bis; bis[key]=(two,frozenset(x for y in comp for x in y),r=='2')
    return P,G,out,order,bis
if __name__=='__main__':
    ok=True
    for n in range(3):
        P,tri,cov,o=build(n); P2,G,o2,_,b2=read(n); assert P==P2
        free,b=build_bis(n,tri); same=o==o2; sameb=b==b2; ok=ok and same and sameb
        print('fam',n,'scalene triples',len(tri),'circles',len(cov),'pairs own',len(o),'file',len(o2),'IDENTICAL' if same else 'DIFF %d'%sum(o.get(k)!=o2.get(k) for k in set(o)|set(o2)),'two-cover',sum(v[1] for v in o.values()),'rational',sum(v[0] is not None for v in o.values()),
          'comps with own gap (vacuous, harmless)',sum(any(x[1] in {y[1] for y in k} for q in v[2] for x in q) for k,v in o.items()))
        print('fam',n,'free bisector pairs',free,'bisector names own',len(b),'file',len(b2),'IDENTICAL' if sameb else 'DIFF %d'%sum(b.get(k)!=b2.get(k) for k in set(b)|set(b2)),
          'rat',sum(v[2] for v in b.values()),'single circle',sum(v[0] for v in b.values()))
    print('RESULT', 'all lists identical' if ok else 'DIFFERENT'); sys.exit(0 if ok else 1)
