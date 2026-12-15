# which rho+n labels (core classes) can reach key points seamA=n-A-1, seam0=n-1, Q=n-2A-1 (eps<=1, t<=1)?
from math import gcd
import sys
res={}
for r in range(20,61):
  for n in range(2,r+1,2):
    if not(2*n>r+3 and 3*n>2*r-6): continue
    m=r-n
    for A in range(1,n//2,2):
      if gcd(A,n)!=1: continue
      cls={'A+n':(A,[0]),'B+n':(2*A,[0,A]),"A'+n":(n-A,[n-A]),"B'+n":(n-2*A,[n-2*A,n-A])}
      keys={'seamA':n-A-1,'seam0':n-1,'Q':n-2*A-1}
      for name,(rho,starts) in cls.items():
        if rho>m: continue
        for s in starts:
          for kn,P in keys.items():
            dist=(P-s)%n
            if dist<=m-rho+1:
              tag=(name,kn)
              if tag in {('A+n','Q'),("B'+n",'seam0'),("B'+n",'seamA'),("B'+n",'Q')}: continue
              res.setdefault(tag,[]).append((r,n,A,s,dist))
for k,v in res.items(): print(k,len(v),'max n',max(x[1] for x in v),v[:4])
