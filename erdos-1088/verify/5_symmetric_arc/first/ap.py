# a=2b: certified upper bound, for every b in [0,45 deg], on pairwise compatible z coming from 2-condition systems.
# Interval arithmetic (numpy, every operation widened by 1e-13 relative + 1e-14); coordinates scaled by 1/b, so b=0 is included.
import numpy as np, math, itertools, networkx as nx, sys, collections
from special import systems
def W(l,h): return (l-1e-13*abs(l)-1e-14,h+1e-13*abs(h)+1e-14)
add=lambda a,b:W(a[0]+b[0],a[1]+b[1]); neg=lambda a:(-a[1],-a[0]); sub=lambda a,b:add(a,neg(b))
def mul(a,b):
    p=[a[i]*b[j] for i in(0,1) for j in(0,1)]; return W(np.minimum.reduce(p),np.maximum.reduce(p))
def sq(a):
    l=np.where((a[0]<=0)&(a[1]>=0),0,np.minimum(a[0]**2,a[1]**2)); return W(l,np.maximum(a[0]**2,a[1]**2))
def inv(a): assert a[0]>0; return W(1/a[1],1/a[0])
sc=lambda t:1.0 if t==0 else math.sin(t)/t
M=int(sys.argv[2]) if len(sys.argv)>2 else 2
XS=[-M,-1,0,1,M]; T,SY=systems(XS)
names=set()
for m,ch in SY:
    if (m is not None)+len(ch)!=2: continue
    if m is not None: (i,g),=ch; j,h=m-i,g
    else: (i,g),(j,h)=ch
    if i==j: raise Exception
    if i>j: i,g,j,h=j,h,i,g
    if i+j==0 and g==h: continue                          # on the axis
    k={i+g,i-g}&{j+h,j-h}
    if k: assert len(k)==1; names.add(('R',i,j,k.pop()))
    else: names|={(i,g,j,h,1),(i,g,j,h,-1)}
names=[n for n in sorted(names,key=str) if not(n[0]=='R' and n[1]+n[2]==0 and n[3]==0)]
def bound(lo,hi):
    b=(lo,hi)
    S=lambda k:(0.,0.) if k==0 else W(abs(k)/2*sc(abs(k)*hi/2),abs(k)/2*sc(abs(k)*lo/2))      # sin(|k|b/2)/b
    assert 9*hi<4.49 or max(abs(n[1]+n[2]-n[3]) for n in names if n[0]=='R')*hi<4.49   # sin(t)/t decreasing there
    X=lambda k:(0.,0.) if k==0 else (lambda v:v if k>0 else neg(v))(W(abs(k)*sc(abs(k)*hi),abs(k)*sc(abs(k)*lo)))
    Y=lambda k:mul((2.,2.),mul(b,sq(S(k))))
    c=lambda g:mul((2.,2.),S(g))
    def cs(t2):   # cos,sin of t2*b/2
        s=1 if t2>=0 else -1; l,h=abs(t2)*lo/2,abs(t2)*hi/2; assert h<math.pi/2
        v=W(math.sin(l),math.sin(h)); return W(math.cos(h),math.cos(l)),(v if s>0 else neg(v))
    P={k:(X(k),Y(k)) for k in XS}; pts=[]; nm=[]
    for n in names:
        if n[0]=='R':
            _,i,j,k=n; e=i+j-k; z=(sub(add(X(i),X(j)),X(e)),sub(add(Y(i),Y(j)),Y(e)))
        else:
            i,g,j,h,s=n; L=c(j-i); r2=sq(c(g)); x=mul((.5,.5),L) if g==h else mul(add(sq(L),sub(r2,sq(c(h)))),mul((.5,.5),inv(L)))
            h2=sub(r2,sq(x))
            if h2[1]<0: continue
            H=W(math.sqrt(max(h2[0],0)),math.sqrt(h2[1])); H=H if s>0 else neg(H)
            C,Sn=cs(i+j); z=(add(X(i),sub(mul(x,C),mul(H,Sn))),add(Y(i),add(mul(x,Sn),mul(H,C))))
        pts.append(z); nm.append(n)
    N=len(pts); Zx=(np.array([z[0][0] for z in pts]),np.array([z[0][1] for z in pts])); Zy=(np.array([z[1][0] for z in pts]),np.array([z[1][1] for z in pts]))
    dz={k:add(sq(sub(Zx,P[k][0])),sq(sub(Zy,P[k][1]))) for k in P}
    A=lambda t:(t[0][:,None],t[1][:,None]); Bb=lambda t:(t[0][None,:],t[1][None,:])
    zz=add(sq(sub(A(Zx),Bb(Zx))),sq(sub(A(Zy),Bb(Zy))))
    ok=np.ones((N,N),bool); ov=lambda p,q:(p[0]<=q[1])&(q[0]<=p[1])
    for i,j in itertools.combinations(P,2):
        d=[zz,A(dz[i]),A(dz[j]),Bb(dz[i]),Bb(dz[j]),sq(c(j-i))]; o=np.zeros((N,N),bool)
        for u,v in itertools.combinations(d,2): o|=ov(u,v)
        ok&=o
    G=nx.Graph(); G.add_nodes_from(range(N)); G.add_edges_from((i,j) for i in range(N) for j in range(i) if ok[i,j] and ok[j,i])
    return N,max(len(q) for q in nx.find_cliques(G))
if __name__=='__main__':
    from extras import extra; E=extra(M); lim=90/M; tot=[]
    print('names',len(names)); n=int(sys.argv[1]); H=collections.Counter(); big=[]
    e=math.pi/2/M/n
    for k in range(n):
        N,q=bound(k*e*(1-1e-15),(k+1)*e*(1+1e-15)); H[q]+=1; big.append((q,round(math.degrees(k*e),4)))
        l,h=math.degrees(k*e)-1e-9,math.degrees((k+1)*e)+1e-9; x=max([v for v,t in E if l<=t<=h],default=0); tot.append((q+x,q,x,round(l,4)))
    print('intervals',n,'clique bounds',sorted(H.items())); print(sorted(big,reverse=True)[:12])
    print('max of clique+extras:',sorted(tot,reverse=True)[:6])
