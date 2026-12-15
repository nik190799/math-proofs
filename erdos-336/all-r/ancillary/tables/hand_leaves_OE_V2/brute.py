import sys
def K(n,c):
    best=None
    for y in range(n):
        pts=sorted(set((j*c)%n for j in range(y+1)))
        gaps=[(pts[(i+1)%len(pts)]-pts[i])%n or n for i in range(len(pts))]
        k=y+max(gaps)-1
        best=k if best is None else min(best,k)
    return best
def Kbox(n,c):
    for s in range(0,2*n):
        for x in range(s+1):
            y=s-x
            if len({(i+j*c)%n for i in range(x+1) for j in range(y+1)})==n: return s
for n in range(4,36):
    for c in range(1,n):
        a,b=K(n,c),Kbox(n,c)
        if a!=b: print("MIS",n,c,a,b)
print("brute ok")
