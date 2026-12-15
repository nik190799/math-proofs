import sys
bad=0; tot=0
for line in open(sys.argv[1]):
    if not line.startswith('OK '): continue
    a,fam,key=line.split('|')
    _,n,r,tgt,found=a.split(); n,r,tgt,found=int(n),int(r),int(tgt),int(found)
    delta=int(sys.argv[2]) if len(sys.argv)>2 else 0
    assert tgt==r*(r+4)//3+n-r-delta
    b={int(x.split('/')[0]):int(x.split('/')[1]) for x in key.split()}
    toks=fam.split()[1:]
    sums={0}; sb=0
    for t in toks:
        d,k=map(int,t.split('x')); assert d in b and d!=n
        sb+=k*b[d]
        for _ in range(k): sums=sums|{s+d for s in sums}
    least={}
    for s in sorted(sums):
        least.setdefault(s%n,s)
    tot+=1
    if len(least)<n: bad+=1; continue
    M=max(least.values()); C=sb+M+(M+r+n-1)//n
    if C!=found or C>tgt: bad+=1
print("checked",tot,"bad",bad)
