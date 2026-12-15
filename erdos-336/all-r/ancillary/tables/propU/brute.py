import sys
def kb(n,c):
    best=None
    for x in range(n):
        for y in range(n):
            if best is not None and x+y>=best: break
            s={(i+j*c)%n for i in range(x+1) for j in range(y+1)}
            if len(s)==n: best=x+y; break
    return best
bad=0
for line in open(sys.argv[1]):
    n,c,k=map(int,line.split())
    if c==0: continue
    if kb(n,c)!=k: bad+=1; print("MISMATCH",n,c,k,kb(n,c))
print("bad",bad)
