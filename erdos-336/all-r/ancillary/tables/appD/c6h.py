import sys
from math import gcd
def T(r): return r*(r+4)//3
def cdiv(a,b): return -((-a)//b)
L3=[9,8,8,7]
def slack(n,E,P):
  # P: dict pos->lam (positions not in E)
  tot=sum(P.values())
  act=set()
  for e in E:
    cand={p for p in P if 1 <= (e-p)%n <= 1+tot}
    while True:
      cov=set()
      for p in cand:
        for t in range(P[p]): cov.add((p+t)%n)
      c=0; miss=0
      while c<n:
        pt=(e-c-1)%n
        if pt not in cov:
          if miss==1: break
          miss+=1
        c+=1
      new={p for p in cand if (e-p)%n < c+P[p]}
      if new==cand: break
      cand=new
    act|=cand
  return 1+sum(P[p] for p in act)
def mkP(n,A,m,l3,l6,extra):
  P={}
  def add(pos,l):
    pos%=n; P[pos]=max(P.get(pos,0),l)
  for k in (0,1,2): add(k*A,l3)
  for k in (1,2,3): add(-k*A,l3)
  for k in range(6): add(k*A,l6)
  for k in range(1,7): add(-k*A,l6)
  for pos,l in extra: add(pos,l)
  return P
def run(l6list,nlo,nhi):
  fails={}; maxsa=0; maxsx=0
  for n in range(nlo,nhi+1,2):
    if n%3==0: continue
    for m in range(4):
      r=n+m; tgt=T(r)+n-r; K=(n+1)//2; l3=L3[m]; l6=l6list[m]
      for A in range(1,(n-1)//2+1):
        if gcd(A,n)!=1: continue
        xcap=n-2*A+m+1; ycap=2*A+m+1
        # case alpha
        E=[0,A,(-2*A)%n,(-A)%n]
        P=mkP(n,A,m,l3,l6,[]); P={p:l for p,l in P.items() if p not in E}
        sa=slack(n,E,P)
        Ext=(n-2*A)*max(0,n-6*A)/2 if 4*A>n-2*sa else 0
        I=cdiv(K*(n-2*A),n)
        Pb=K*(m+2)+ (K/n)*(n*n/2+2*A*sa+Ext) + (n+m+1)+r+1 + cdiv(2*r+2*A*I,n)
        if A<=m+1+sa: Pb=max(Pb, K*(m+2+A+sa)+r+1+cdiv(2*r+2*A*K,n))
        # B'-only alternative: E={-2A,-A}, lam at 0,A = max(l3,xcap)
        E2=[(-2*A)%n,(-A)%n]
        P2=mkP(n,A,m,l3,l6,[(0,max(l3,xcap)),(A,max(l3,xcap))]); P2={p:l for p,l in P2.items() if p not in E2}
        s2=slack(n,E2,P2); y=cdiv(n-s2,2)
        Bp=K*(m+2+n-y)+r+1+cdiv(2*r+K*(n-2*A),n)
        E3=[0,A]
        P3=mkP(n,A,m,l3,l6,[((-2*A)%n,max(l3,ycap)),((-A)%n,max(l3,ycap))]); P3={p:l for p,l in P3.items() if p not in E3}
        s3=slack(n,E3,P3); x=cdiv(n-s3,2)
        Bo=K*(m+2+n-x)+r+1+cdiv(2*r+2*A*K,n)
        ca=min(Pb,Bp,Bo)
        maxsa=max(maxsa,sa)
        # case x<l3
        P4=mkP(n,A,m,l3,l6,[]); P4={p:l for p,l in P4.items() if p not in E2}
        sx=slack(n,E2,P4); y=cdiv(n-sx,2)
        cx=K*(m+2+n-y)+r+1+cdiv(2*r+K*(n-2*A),n) if y<=ycap else 0
        P5=mkP(n,A,m,l3,l6,[]); P5={p:l for p,l in P5.items() if p not in E3}
        sy=slack(n,E3,P5); x=cdiv(n-sy,2)
        cy=K*(m+2+n-x)+r+1+cdiv(2*r+2*A*K,n) if x<=xcap else 0
        maxsx=max(maxsx,sx,sy)
        if max(ca,cx,cy)>tgt:
          fails.setdefault(m,[]).append((n,A))
  return fails,maxsa,maxsx
l6=[4,3,2,int(sys.argv[1])]
f,a,b=run(l6,int(sys.argv[2]),int(sys.argv[3]))
for m in f: print(m, "last n",max(x[0] for x in f[m]),"count",len(f[m]))
print("max s_alpha",a,"max sx/sy",b)
