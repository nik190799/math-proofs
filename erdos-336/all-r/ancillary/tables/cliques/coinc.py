# Lists the even n (<= 2000) at which a coincidence used in the hand proof can occur.
from math import gcd
def pm(a,b,m): return (a-b)%m==0 or (a+b)%m==0
hits={}
for n in range(4,2001,2):
    N=n//2; why=[]
    if N%2==1 and N%3!=0 and N>1:
        i3=pow(3,-1,N); A=[1,2,2*i3%N]; B=[3,6,2]
        if pm(3,1,N) or pm(27,1,N): why.append('A:3^k=±1')
        for a in A:
            for b in B:
                if (a,b)!=(2,2) and pm(a,b,N): why.append('A:A∩3A')
    if N%2==0 and n%3!=0:
        if pm(9*(1+N),1,n): why.append('B:9(1+N)=±1')
        if pm(3,1,N) or pm(27,1,N): why.append('B:3^k=±1 mod N')
        if pm(27,1,n): why.append('B:27=±1 mod n')
        i3=pow(3,-1,N)
        if pm(i3,3,N) or pm(i3,1,N) or pm(1,3,N): why.append('B:{1,1/3}∩{1,3}')
    if N%2==0 and n>=8 and pm(1+N,1,n): why.append('twist=±1')
    if why: hits[n]=sorted(set(why))
for k,v in hits.items(): print(k,v)
