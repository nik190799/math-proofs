def norm(a,b): return abs(a)+abs(b) if a*b>=0 else max(abs(a),abs(b))
ex=[]
for n in range(5,20001,2):
  if n%3==0: continue
  i2=pow(2,-1,n); i3=pow(3,-1,n)
  hit=False
  for a in range(-3,4):
    for b in range(-3,4):
      if (a,b)==(0,0) or norm(a,b)>3: continue
      v=(pow(2,a,n) if a>=0 else pow(i2,-a,n))*(pow(3,b,n) if b>=0 else pow(i3,-b,n))%n
      if v in (1,n-1): hit=True
  if hit: ex.append(n)
print(ex)
# part (b): odd 3|n: 2^k = +-1 for k<=3
print([n for n in range(9,20001,6) if any(pow(2,k,n) in (1,n-1) for k in (1,2,3))])
