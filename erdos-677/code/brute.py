# Independent sanity check straight from the definition (no algebra): collisions of lcm of 3 consecutive ints.
import math
N=3*10**6; seen={}; hits=[]
for a in range(1,N):
    L=math.lcm(a,a+1,a+2)
    if L in seen: hits.append((seen[L],a,L))
    else: seen[L]=a
print('collisions (first block start, second block start, lcm):',hits)
# k=2 too
seen={};h2=[]
for a in range(1,N):
    L=a*(a+1)//math.gcd(a,a+1)
    if L in seen: h2.append((seen[L],a))
    seen[L]=a
print('k=2 collisions:',h2)
