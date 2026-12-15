def cd(a,b): return -(-a//b)
lam=[4,3,2,1]
def run(sfun,only3=False,R=20000):
    last={}
    for m in range(4):
        s=sfun(m); lf=0
        for n in range(5,R,2):
            if only3 and n%3==0: continue
            r=n+m
            if r<19: continue
            TGT=r*(r+4)//3-m
            A=(n-1)//2
            # L2*: max over A of A(n-A)+ceil((A(n-A)+r)/n): increasing in A
            c2=(n-1)*(m+2+s)+A*(n-A)+cd(A*(n-A)+r,n)
            c1=(n-1)*(m+2+s)+cd((n-1)*(n-1)+r,n)
            if max(c1,c2)>TGT: lf=r
        last[m]=lf
    return last
for name,f in [('6lam+4',lambda m:6*lam[m]+4),('uniform28',lambda m:28),('per-m 6max(lam,m)+4',lambda m:6*max(lam[m],m)+4),('sharp 6max+1+m',lambda m:6*max(lam[m],m)+1+m)]:
    a=run(f); b=run(f,True)
    print(name,'all odd n:',a,'max',max(a.values()),' 3∤n:',b,'max',max(b.values()))
