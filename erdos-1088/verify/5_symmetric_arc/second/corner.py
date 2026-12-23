# blow-up at a=60deg (s=1/sqrt3), r=b-ratio t/s -> 0 or 1. exact coefficients in Q(sqrt3)
import sys; TG=int(sys.argv[1]) if len(sys.argv)>1 else 26; sys.argv=['x',str(TG)]
import boxes as B, numpy as np, time
from fractions import Fraction as Fr
from math import comb, sqrt
from boxes import *
add=lambda x,y:(x[0]+y[0],x[1]+y[1]); smul=lambda c,x:(c*x[0],c*x[1])
def p3(i): # 3^{-i/2}
    return (Fr(1,3**(i//2)),Fr(0)) if i%2==0 else (Fr(0),Fr(1,3**((i+1)//2)))
def local(st,end):
    # s=(1+u)/sqrt3, t=s*r, r=v or 1-v -> poly in u,v
    p=parse(st); d={}
    for (i,j),c in p.to_dict().items():
        c=int(c); i=int(i); j=int(j); n=i+j; w=p3(n)
        rv=[(j,1)] if end==0 else [(k,comb(j,k)*(-1)**k) for k in range(j+1)]
        for k in range(n+1):
            for l,e in rv: d[(k,l)]=add(d.get((k,l),(0,0)),smul(c*comb(n,k)*e,w))
    return {k:v for k,v in d.items() if v!=(0,0)}
def interp(d,chart,M,dl):
    # chart 0: u=m v, m=-M+2M X, v=dl*Y ; chart +-1: u=+-w, v=k w, k=X/M, w=dl*Y
    e={}
    for (i,j),c in d.items():
        if chart==0: key=(i,i+j); c2=c
        else: key=(j,i+j); c2=smul(chart**i,c)
        e[key]=add(e.get(key,(0,0)),c2)
    e={k:v for k,v in e.items() if v!=(0,0)}
    m=min(k[1] for k in e)
    n1=max(k[0] for k in e); n2=max(k[1] for k in e)-m
    A=[[(Fr(0),Fr(0))]*(n2+1) for _ in range(n1+1)]
    for (i,j),c in e.items():
        c=smul(dl**(j-m),c)
        if chart==0:
            for q in range(i+1): A[q][j-m]=add(A[q][j-m],smul(Fr(comb(i,q))*(2*M)**q*(-M)**(i-q),c))
        else: A[i][j-m]=add(A[i][j-m],smul(Fr(1,M**i),c))
    def conv(v):
        N=len(v)-1; o=[]
        for b in range(N+1):
            z=(Fr(0),Fr(0))
            for i in range(b+1): z=add(z,smul(Fr(comb(b,i),comb(N,i)),v[i]))
            o.append(z)
        return o
    A=[conv(r) for r in A]; A=list(map(list,zip(*A))); A=[conv(r) for r in A]; A=list(map(list,zip(*A)))
    from decimal import Decimal,getcontext
    getcontext().prec=60; r3=Decimal(3).sqrt()
    ev=lambda x: Decimal(x[0].numerator)/Decimal(x[0].denominator)+r3*Decimal(x[1].numerator)/Decimal(x[1].denominator)
    V=[[ev(x) for x in r] for r in A]; mx=max(abs(x) for r in V for x in r)
    return np.array([[float(x/mx) for x in r] for r in V])
def run(al0,ids0,cnt,TARGET,eps=2**-22):
    stack=[(0.,1.,0.,1.,al0,ids0)]; nb=best=0; bad=[]
    while stack:
        s0,s1,r0,r1,al,ids=stack.pop(); nb+=1
        c,w,live=cnt(al,ids)
        if c<=TARGET: best=max(best,c); continue
        if s1-s0<eps or r1-r0<eps:
            bad.append((c,w,s0,r0)); 
            if len(bad)>50: break
            continue
        ax=0 if s1-s0>=r1-r0 else 1; A=[{},{}]
        for i,b in al.items():
            for h,X in enumerate(split(b,ax)):
                if X.min()<=1e-11 and X.max()>=-1e-11: A[h][i]=X
        m=(s0+s1)/2 if ax==0 else (r0+r1)/2
        for h in (0,1):
            stack.append(((m if h else s0,s1 if h else m,r0,r1) if ax==0 else (s0,s1,m if h else r0,r1 if h else m))+(A[h],live))
    return nb,best,bad
if __name__=='__main__':
    wt,IS,trip=setup()
    M=8; dl=Fr(1,1024)
    for end in (0,1):
        loc=[local(f,end) for f in facs]
        for chart in (0,1,-1):
            al={i:interp(d,chart,M,dl) for i,d in enumerate(loc)}
            al={i:b for i,b in al.items() if b.min()<=1e-11 and b.max()>=-1e-11}
            nb,best,bad=run(al,list(range(len(IS))),lambda a,i:count_(a,i,wt,IS,trip),TG)
            print('r->',end,'chart',chart,'alive',len(al),'boxes',nb,'max',best,'bad',len(bad),sorted(bad)[::-1][:5],flush=True)
