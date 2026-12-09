import math
# 1. k=4 algebra identities on real numbers
P=lambda t:t*(t+1)*(t+2)*(t+3)
for a in range(1,2000):
    Y=2*a+3; V=a*a+3*a+1
    assert P(a)==V*V-1 and 4*V+5==Y*Y
    L=math.lcm(a,a+1,a+2,a+3); assert L==(P(a)//6 if a%3==0 else P(a)//2)
    # if U^2=3V^2-2 then 16U^2 = 3Y^4-30Y^2+43
    assert 16*(3*V*V-2)==3*Y**4-30*Y**2+43
    # b-side: 48V'^2 = X^4-10X^2+57 where U=(X^2-5)/4, 3V'^2=U^2+2
    U=V; X=Y; assert 16*(U*U+2)==X**4-10*X**2+57
    L3=math.lcm(a,a+1,a+2); assert L3==(a*(a+1)*(a+2) if a%2 else a*(a+1)*(a+2)//2)
print('identities ok')
# 2. brute cross-check of Sage lists: all integral points with 0<=x<=2e7
A={0,1,3,4,25,27,43,129,147,507}; B={0,1,3,9,16,19,27,36,49,57,75,171,243,513,867,2299,5700}
for c,S in [(129,A),(513,B)]:
    found=set()
    for x in range(0,20_000_001):
        f=x*(x*x-30*x+c)
        if f>=0:
            r=math.isqrt(f)
            if r*r==f: found.add(x)
    print(c,'brute x<=2e7 matches Sage list:',found==S, sorted(found-S), sorted(S-found))
# 3. the pairs
print(P(3)==3*P(2),P(7)==3*P(5),[P(1)==3*P(a) for a in (2,5)])
