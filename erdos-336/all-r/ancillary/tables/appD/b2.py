import math
lam={0:4,1:3,2:2,3:1}
def T(r): return r*(r+4)//3
def cdiv(a,b): return -((-a)//b)
for plus in (1,4):
  last={}
  for m in range(4):
    lp=max(lam[m],m); s=6*lp+plus
    for n in range(23,1200,2):
      r=n+m; tgt=T(r)+n-r
      S1=(n-1)*(m+2+s)+cdiv((n-1)**2+r,n)
      worst=S1
      for A in range(1,(n-1)//2+1):
        L2=(n-1)*(m+2)+(n-A)*(A+s)+cdiv(A*(n-A)+r,n)
        worst=max(worst,L2)
      if worst>tgt: last[m]=(n,r)
  print("s=6l'+%d"%plus,last)
