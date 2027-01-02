# Blow-ups for Lemma 15 (b). Reads curves.txt (symmetric.py) and writes the 31 chart files that are listed with their parameter ranges in charts.txt.
# First step: at each of the 9 corners (a0,b0) the coordinates (a,b)=(a0,b0)+r(s,m) (chart x) or (a0,b0)+r(m,s) (chart y), s=+1 or -1 (letters p, m).
# Second step, for the charts 0yp, 2xp and 6xm: at a point (r,m)=(0,m0) the coordinates (r,m-m0)=(R,sRt) (x) or (Rt,sR) (y), 0<t<1.
# Every polynomial is multiplied by a constant that makes it integral and divided by the largest possible power of the new radius.
import os,sys,hashlib; HERE=os.path.dirname(os.path.abspath(__file__))
from math import comb
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
need(hashlib.sha256(open('curves.txt','rb').read()).hexdigest()=='03947d3e1b3951b378ab72257fe16a8d05199b0387806a86758147d90784d231','curves.txt')
def read(name):
    L=open(name).read().split('\n'); n=int(L[0].split()[0]); P=[]
    for l in L[1:n+1]:
        v=list(map(int,l.split()))[1:]; P.append([tuple(v[i:i+4]) for i in range(0,len(v),4)])
    return P,L[0],'\n'.join(L[n+1:])
def shift(P,p,q,n,deg):      # integer Taylor coefficients of n^deg*f(p/n+X,q/n+Y)
    T=[]
    for f in P:
        c={}
        for i,j,_,co in f:
            need(i+j<=deg,'degree')
            for u in range(i+1):
                for v in range(j+1): c[u,v]=c.get((u,v),0)+co*comb(i,u)*comb(j,v)*p**(i-u)*q**(j-v)*n**(deg-(i-u)-(j-v))
        T.append({m:x for m,x in c.items() if x})
    return T
def write(name,T,ch,sx,sy,head,tail):   # chart x: X=sx*r, Y=sy*r*m;  chart y: X=sx*r*m, Y=sy*r
    with open(name,'w') as h:
        h.write(head+'\n')
        for c in T:
            lo=min(u+v for u,v in c); e={}
            for (u,v),x in c.items(): k=(u+v-lo,v if ch=='x' else u); e[k]=e.get(k,0)+x*sx**u*sy**v
            e={k:x for k,x in sorted(e.items()) if x}; h.write("%d "%len(e)+" ".join("%d %d 0 %d"%(i,j,x) for (i,j),x in e.items())+"\n")
        h.write(tail)
names=[l.split()[0] for l in open(HERE+'/charts.txt').read().split('\n')[1:] if l]
P,head,tail=read('curves.txt'); done=[]
for k,(p,q,n) in enumerate([(0,0,1),(0,1,2),(0,1,1),(1,1,3),(1,1,2),(1,2,2),(1,1,1),(1,2,3),(1,3,3)]):
    T=shift(P,p,q,n,3)
    for ch in 'xy':
        for s in(1,-1):
            name='chart_%d%s%s.txt'%(k,ch,'p' if s>0 else 'm')
            if name in names: done.append(name); write(name,T,ch,s if ch=='x' else 1,s if ch=='y' else 1,head,tail)
for base,m0,s,out in(('chart_0yp',0,1,'chart_0yp_0'),('chart_0yp',1,-1,'chart_0yp_1'),('chart_6xm',-1,1,'chart_6xm_0'),('chart_6xm',0,-1,'chart_6xm_1'),('chart_2xp',0,-1,'chart_2xp_0')):
    Q,head,tail=read(base+'.txt'); T=shift(Q,0,m0,1,9)
    for ch in 'xy': name=out+ch+'.txt'; done.append(name); write(name,T,ch,1,s,head,tail)
need(sorted(done)==sorted(names) and len(names)==31,'list of charts'); print('CLOSED:',len(done),'charts')
