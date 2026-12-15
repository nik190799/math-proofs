from math import ceil
def T(r): return r*(r+4)//3
def cd(a,b): return -(-a//b)
f1=[];f2=[]
for r in range(8,3001):
    for n in range(2,r+1):
        if 2*n<=r+3: continue
        m=r-n
        if m>n-4: continue
        tgt=T(r)+n-r
        K=(n+5)//3
        if m>=4 and K*(r+1)+cd((K+1)*r,n)>tgt: f1.append((r,m))
        if n%3==0 and m>=2:
            K=n//3+1
            if K*(r+1)+cd((K+1)*r,n)>tgt: f2.append((r,m))
print("A(i) exact form failures with m>=4:",sorted(set(r for r,m in f1)))
print("A(ii) exact form failures with m>=2:",sorted(set(r for r,m in f2)))
