# Test of blow.py for all 31 charts, by exact symbolic computation: every polynomial of a chart, times a monomial in the new coordinates, is a constant multiple of the polynomial
# of curves.txt at the point (a,b) that the chart describes. Also the largest coefficient sum (below 1400 is used in the text). Run in the folder with curves.txt and the charts.
import os,sys; HERE=os.path.dirname(os.path.abspath(__file__))
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
from fractions import Fraction as F
def read(n):
    L=open(n).read().split('\n'); a,b=map(int,L[0].split()); P=[]
    for l in L[1:a+1]:
        v=list(map(int,l.split()))[1:]; c={}
        for i in range(0,len(v),4): c[v[i],v[i+1]]=c.get((v[i],v[i+1]),0)+v[i+3]
        P.append(c)
    return P,'\n'.join(L[a+1:]).strip()
def mul(p,q):
    r={}
    for (a,b),x in p.items():
        for (c,d),y in q.items(): r[a+c,b+d]=r.get((a+c,b+d),0)+x*y
    return r
r={(1,0):1}; t={(0,1):1}; rt={(1,1):1}
def lin(c,p,s): d={k:v*s for k,v in p.items()}; d[0,0]=d.get((0,0),0)+c; return {k:v for k,v in d.items() if v}
C=[(0,0),(0,F(1,2)),(0,1),(F(1,3),F(1,3)),(F(1,2),F(1,2)),(F(1,2),1),(1,1),(F(1,3),F(2,3)),(F(1,3),1)]
def first(name,R,M):   # chart k,ch,sign at polynomials R (radius), M
    k=int(name[6]); ch=name[7]; s=1 if name[8]=='p' else -1; x0,y0=C[k]; RM=mul(R,M)
    return (lin(x0,R,s),lin(y0,RM,1)) if ch=='x' else (lin(x0,RM,1),lin(y0,R,s))
def maps(name):
    n=name[:-4]
    if len(n)==9: return first(n,r,t)
    base,suf=n[:9],n[10:]; ch=suf[-1]
    R,Q=(r,rt) if ch=='x' else (rt,r)      # x: radius=r, m-m0=+-r*t ; y: m-m0=+-r, radius=r*t
    if base=='chart_0yp': m0,s=((0,1),(1,-1))[int(suf[0])]
    elif base=='chart_6xm': m0,s=((-1,1),(0,-1))[int(suf[0])]
    else: m0,s=0,-1
    return first(base,R,lin(m0,Q,s))
f0,tail=read('curves.txt'); mx=0; me=0; names=[l.split()[0] for l in open(HERE+'/charts.txt')][1:]; need(len(f0)==15720 and len(names)==31,'counts')
for n in names:
    g,t2=read(n); need(t2==tail and len(g)==len(f0),'list '+n); A,B=maps(n); pa=[{(0,0):1}]; pb=[{(0,0):1}]
    for i in range(8): pa.append(mul(pa[-1],A)); pb.append(mul(pb[-1],B))
    pp={}; ms=0
    for f,h in zip(f0,g):
        e={}
        for (i,j),c in f.items():
            if (i,j) not in pp: pp[i,j]=mul(pa[i],pb[j])
            for k,v in pp[i,j].items(): e[k]=e.get(k,0)+c*v
        e={k:v for k,v in e.items() if v}; need(e,'zero polynomial')
        u=[min(k[z] for k in e) for z in(0,1)]; w=[min(k[z] for k in h) for z in(0,1)]
        d=(u[0]-w[0],u[1]-w[1]); need(min(d)>=0,'monomial')
        q={F(e.get((k[0]+d[0],k[1]+d[1]),0))/v for k,v in h.items()}; need(len(q)==1 and len(e)==len(h) and q.pop()!=0,'polynomial in '+n)
        ms=max(ms,sum(map(abs,h.values()))); me=max(me,max(max(k) for k in h))
    mx=max(mx,0 if n[:7]=='chart_8' else ms); print(n,'identity for',len(g),'polynomials, largest coefficient sum',ms,flush=True)
need(mx<1400 and me<8,'coefficient sum or exponent'); print('CLOSED: all 31 charts are right; coefficient sums, without chart_8 (scaled by box.cpp), at most',mx,'exponents at most',me)
