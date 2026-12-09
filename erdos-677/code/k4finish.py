# Filter Sage's integral points for x = 3*Z^2, Z odd; map to block starts.
import math
A=[(0,0),(1,-10),(3,-12),(4,-10),(25,-10),(27,-36),(43,-172),(129,-1290),(147,-1596),(507,-11076)]
B=[(0,0),(1,-22),(3,-36),(9,-54),(16,-68),(19,-76),(27,-108),(36,-162),(49,-266),(57,-342),(75,-540),(171,-2052),(243,-3564),(513,-11286),(867,-25092),(2299,-109516),(5700,-429210)]
for c,pts in [(129,A),(513,B)]:
    assert all(y*y==x**3-30*x*x+c*x for x,y in pts)
    starts=[]
    for x,_ in pts:
        if x%3==0 and math.isqrt(x//3)**2==x//3:
            Z=math.isqrt(x//3)
            if Z%2==1 and Z>=5: starts.append((Z-3)//2)
    print(c,'block starts >= 1:',starts)
P=lambda t:t*(t+1)*(t+2)*(t+3)
for a in [2,5]:
    for b in [1,3,7]:
        if P(b)==3*P(a): print('P(b)=3P(a):',a,b,'lcm',math.lcm(*range(a,a+4)),math.lcm(*range(b,b+4)))
