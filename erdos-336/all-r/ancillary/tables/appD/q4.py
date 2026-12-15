from math import gcd
def T(r): return r*(r+4)//3
def cdiv(a,b): return -((-a)//b)
def rows(n,e,m,newu2,balanced):
  r=n+m; A=(n+e)//4; Ap=n-A; B=2*A; Bp=n-2*A; em=max(-e,0)
  u2old=1+em
  u2new=1+(em if em<=5-m else 0)
  u2=u2new if newu2 else u2old
  K=cdiv(n+5,2)
  out={}
  # PG
  I = cdiv(K*Bp,n) if balanced else cdiv(K,2); J=K-I
  M=max(I*B,J*Bp)
  out['PG']=I*(A+m+2+u2old)+J*(A+m+3)+M+r+1+cdiv(M+2*r,n)
  # PA: C4 I x A', J x B
  J = (n-2)*Ap//(2*n) if balanced else cdiv(3*n,8); I=n-1-2*J
  M=max(I*Ap,J*B+Ap)
  out['PA']=I*(m+3)+J*(A+m+2+u2)+M+cdiv(M+r,n)
  # QG: C3 I x A, J x B'
  J = (n-2)*A//n if balanced else cdiv(n,4); I=n-1-2*J
  M=max(I*A,J*Bp+A)
  out['QG']=I*(A+m+2+u2)+J*(A+m+3)+M+cdiv(M+r,n)
  # QAA
  M=A*(n-A)
  out['QAA']=(n-1)*(m+3)+M+cdiv(M+r,n)
  return out
for newu2 in (False,True):
  for bal in (False,True):
    last=None
    for n in range(60,3001):
      for m in range(4):
        r=n+m; tgt=T(r)+n-r
        for e in range(-9,10):
          if e==0 or (n+e)%4: continue
          A=(n+e)//4
          if gcd(A,n)!=1: continue
          o=rows(n,e,m,newu2,bal)
          for k,v in o.items():
            if v>tgt:
              if last is None or r>=last[0]: last=(r,n,m,e,k,v-tgt)
    print("newu2",newu2,"balanced",bal,"last fail",last)
