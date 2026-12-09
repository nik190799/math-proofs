# Check: for a block of k consecutive integers, D = product/lcm satisfies  k!/lcm(1..k) | D | k!  ... (claim)
# hence for any two blocks  product ratio  P(m)/P(n) = D(m)/D(n)  when lcms agree, and it lies in [1/lcm(1..k), lcm(1..k)].
import math
bad=0
for k in range(2,41):
    Lk=math.lcm(*range(1,k+1)); kf=math.factorial(k); lo=kf//Lk
    for n in range(0,3000):
        P=math.prod(range(n+1,n+k+1)); D=P//math.lcm(*range(n+1,n+k+1))
        if kf%D or D%lo: bad+=1; print('FAIL',k,n,D)
print('failures:',bad)
