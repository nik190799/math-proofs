# Corollary L1 non-S' part: exact N/U case bounds for n in ((r+3)/2, 2r/3-2], r=16..300
from math import gcd
def T(r): return r*(r+4)//3
def cd(a,b): return -(-a//b)
fails=[]; empty=[]
for r in range(16,301):
    ns=[n for n in range(2,r+1) if 2*n>r+3 and 3*n<=2*r-6]
    if not ns: empty.append(r)
    for n in ns:
        tgt=T(r)+n-r
        for g in range(2,n//2+1):
            if n%g==0:
                K=n//g+g-2
                if K*(r+1)+cd((K+1)*r,n)>tgt: fails.append((r,n,'N',g))
        for c in range(2,n//2+1):
            if gcd(c,n)==1:
                K=c+cd(n,c)-2
                if K*(r+1)+cd((K+1)*r,n)>tgt: fails.append((r,n,'U',c))
print("L1 non-S' exact N/U, r=16..300: fails",len(fails),fails[:5],"; empty n-range at r =",empty)
# hand inequality r>=46 with crude closed form, all r up to 5000
bad=[r for r in range(46,5001) for n in range(r//2,r+1) if 2*n>r+3 and 3*n<=2*r-6 and (n/2+1)*(r+1)+r/2+5>T(r)+n-r]
print("crude closed form fails r in [46,5000]:",bad[:5])
bad2=[r for r in range(16,46) for n in range(r//2,r+1) if 2*n>r+3 and 3*n<=2*r-6 and (n/2+1)*(r+1)+r/2+5>T(r)+n-r]
print("crude closed form fails r<46 (expected some):",sorted(set(bad2)))
