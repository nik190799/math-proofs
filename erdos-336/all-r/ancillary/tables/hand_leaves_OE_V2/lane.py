# (3,3) coset lane cover, n=3k, c=±1+j'k; direct coverage + counts
def covers(n,c,x,y):
    return len({(i+t*c)%n for i in range(x+1) for t in range(y+1)})==n
bad=0; cnt=0
for k in range(5,1001):
    n=3*k
    for jp in (1,2):
        cls = 1 if jp==1 else 0
        ys=[y for y in range(2,k) if y%3==cls]
        for y in (ys[0],ys[-1]) if k<300 else (ys[0],):
            x=k+1-y
            for c in ((1+jp*k)%n, (-1-jp*k)%n):
                cnt+=1
                if not covers(n,c,x,y): bad+=1; print("BAD",n,jp,y,c)
print("lane cases",cnt,"bad",bad)
# counts
def T(r): return r*(r+4)//3
def C(K,r,n): return K*(r+1)+(-(-(K+1)*r//n))
for k in range(4,3001):
    n=3*k; K=k+1
    for m in (1,2,3):
        r=n+m; d=T(r)-m-C(K,r,n)
        exp={1:-5,2:k-4,3:2*k-4}[m]
        if d!=exp: print("COUNTDIFF",k,m,d,exp)
    for m in range(4,n-3):
        r=n+m
        if r>=34 and T(r)-m-C(K,r,n)<0: print("FAILm>=4",n,m)
print("counts done")
