from math import ceil
def T(r): return r*(r+4)//3
bad=[]
for r in range(16,3001):
    for n in range(2,(r+3)//2+1):
        tgt=T(r)+n-r
        S2=(n-1)*(r+2-n)+(n+1)**2/4+r; U=(n/2+1)*(r+1)+r; N=(n/2)*(r+1)+r; S1=(n-1)*(r+3-n)+r
        for nm,v in (('S2',S2),('U',U),('N',N),('S1',S1)):
            if v>tgt and r>=63: bad.append((r,n,nm))
            if v>tgt and nm=='S1' and r>=14: bad.append((r,n,nm))
            if v>tgt and nm=='U' and r>=27: bad.append((r,n,nm))
print("closed-form failures (S2 r>=63, U r>=27, S1 r>=14, all n<=(r+3)/2, r<=3000):",bad[:5],len(bad))
# smallest r from which S2 closed form passes for all n
for nm in ('S2','U','S1'):
    last=None
    for r in range(6,200):
        ok=True
        for n in range(2,(r+3)//2+1):
            tgt=T(r)+n-r
            v={'S2':(n-1)*(r+2-n)+(n+1)**2/4+r,'U':(n/2+1)*(r+1)+r,'S1':(n-1)*(r+3-n)+r}[nm]
            if v>tgt: ok=False
        if not ok: last=r
    print(nm,"last failing r <200:",last)
