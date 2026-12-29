# blow-up at the seven degenerate corners: writes chart files chart_*.txt : (a,b)=(x0,y0)+r*(dx,dy), direction (s,m) or (m,s), -1<=m<=1, 0<r<=R
from math import comb
L=open('curves.txt').read().split('\n'); np_,nq=map(int,L[0].split()); pol=[]
for l in L[1:np_+1]:
    v=list(map(int,l.split()))[1:]; pol.append([tuple(v[i:i+4]) for i in range(0,len(v),4)])
tail='\n'.join(L[np_+1:])
corners=[(0,0,1,['a>0','b>a']),(0,1,2,['a>0']),(0,1,1,['a>0','b<1']),(1,1,3,['b>a']),(1,1,2,['b>a']),(1,2,2,['b<1']),(1,1,1,['b>a','b<1'])]
names=[]
for k,(p,q,n,cons) in enumerate(corners):
    # integer Taylor coefficients: f(p/n+X,q/n+Y)*n^3
    T=[]
    for f in pol:
        c={}
        for i,j,_,co in f:
            for u in range(i+1):
                for v in range(j+1):
                    c[u,v]=c.get((u,v),0)+co*comb(i,u)*comb(j,v)*p**(i-u)*q**(j-v)*n**(3-(i-u)-(j-v))
        c={m:x for m,x in c.items() if x}; lo=min(u+v for u,v in c); T.append((lo,c))
    for ch in 'xy':
        for s in(1,-1):
            # admissible m interval inside [-1,1]
            lo,hi=-1,1; ok=True
            for t in cons:
                # dx,dy=(s,m) for x, (m,s) for y
                if ch=='x': 
                    if t=='a>0': ok&=s>0
                    if t=='b>a': lo=max(lo,s)
                    if t=='b<1': hi=min(hi,0)
                else:
                    if t=='a>0': lo=max(lo,0)
                    if t=='b>a': hi=min(hi,s)
                    if t=='b<1': ok&=s<0
            if not ok or lo>=hi: continue
            name='chart_%d%s%s.txt'%(k,ch,'p' if s>0 else 'm'); names.append((name,lo,hi))
            with open(name,'w') as h:
                h.write("%d %d\n"%(np_,nq))
                for l0,c in T:
                    e={}
                    for (u,v),x in c.items():
                        key=(u+v-l0, v if ch=='x' else u); e[key]=e.get(key,0)+x*(s**(u if ch=='x' else v))
                    h.write("%d "%len(e)+" ".join("%d %d 0 %d"%(i,j,x) for (i,j),x in e.items())+"\n")
                h.write(tail)

# chart 0yp is (a,b)=(r*m,r), 0<m<1; blow up again at (r,m)=(0,0) and (0,1): (r,m-m0)=(R,s*R*t) and (R*t,s*R), 0<t<1, s=+1 or -1
L=open('chart_0yp.txt').read().split('\n'); pol=[]
for l in L[1:np_+1]:
    v=list(map(int,l.split()))[1:]; pol.append([tuple(v[i:i+4]) for i in range(0,len(v),4)])
out=[]
for m0,s in((0,1),(1,-1)):
    for ch in 'xy':
        name='chart_0yp_%d%s.txt'%(m0,ch); out.append((name,0,1))
        with open(name,'w') as h:
            h.write("%d %d\n"%(np_,nq))
            for f in pol:
                c={}
                for i,j,_,co in f:
                    for v in range(j+1):
                        if m0==0 and v<j: continue
                        c[i,v]=c.get((i,v),0)+co*comb(j,v)
                c={k:x for k,x in c.items() if x}; lo=min(u+v for u,v in c); e={}
                for (u,v),x in c.items():
                    key=(u+v-lo, v if ch=='x' else u); e[key]=e.get(key,0)+x*s**v
                h.write("%d "%len(e)+" ".join("%d %d 0 %d"%(i,j,x) for (i,j),x in e.items())+"\n")
            h.write(tail)
q=0.00390625
rows=[(n,a,b) if n!='chart_0yp.txt' else (n,q,1-q) for n,a,b in names]+out
open('charts.txt','w').write('curves.txt\n'+''.join('%s 0 0.00390625 %r %r\n'%(n,a,b) for n,a,b in rows))
print(len(rows),"charts")
