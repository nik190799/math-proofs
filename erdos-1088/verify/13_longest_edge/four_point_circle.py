# Checks the four-point lemma of Section 9 at random radii: "violations" must be 0.
import math,random
random.seed(1);v=0;tight=0;yes=0;w=0
for _ in range(400000):
    r,s=random.random(),random.random()
    if r+s<=1 or r==s: continue
    th=math.acos((r*r+s*s-1)/(2*r*s)); al=2*math.asin(min(1,1/(2*s))) if s>=.5 else math.pi
    # allowed directions from b (radians): [0,2th], minus (al,2pi-al). largest configuration not in an open half circle exists iff every gap<=pi possible
    A=[x*2*th/720 for x in range(721)]; A=[x for x in A if x<=al+1e-12 or x>=2*math.pi-al-1e-12] if s>.5 else A
    A.append(2*th if (s<=.5 or 2*th>=2*math.pi-al or 2*th<=al) else 0); A=sorted(set(A))
    gap=max([A[i+1]-A[i] for i in range(len(A)-1)]+[2*math.pi-A[-1]])
    ok=gap<=math.pi+1e-12
    # 4 points spaced also need: closing gap from last to b
    bon=(r*r+s*s<=1) if s<=.5 else (2*r+math.sqrt(4*s*s-1)<=math.sqrt(3))
    if ok: yes+=1
    v+= ok and s<=3**-.5 and not bon; tight+= bon and s<=3**-.5-.005 and not ok
    w+= ok and s>.5
print('possible',yes,'violations',v,'bonus true but impossible',tight,'| planted s<=1/2 would be violated',w)
