# all (a,b) != 0 with hex norm <= 3; values |2^a+ 3^b+ -/+ 2^a- 3^b-|; odd 3-free divisors
def norm(a,b): return abs(a)+abs(b) if a*b>=0 else max(abs(a),abs(b))
vals=set()
for a in range(-3,4):
  for b in range(-3,4):
    if (a,b)!=(0,0) and norm(a,b)<=3:
      P=2**max(a,0)*3**max(b,0); Q=2**max(-a,0)*3**max(-b,0)
      vals.add(abs(P-Q)); vals.add(P+Q)
print(sorted(vals))
ns=sorted({d for v in vals if v>0 for d in range(5,v+1) if v%d==0 and d%2 and d%3})
print("odd 3-free n>=5 dividing some value:",ns)
