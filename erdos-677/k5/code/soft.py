# Check: two disjoint blocks of five consecutive positive integers never have
# product ratio 2^x 3^y.  Equivalent: the multisets of prime powers p^e (p>=5) exactly dividing block elements agree.
# Signature S(a) = sum_{i<5} h(a+i), h(n) = sum over p^e || n, p>=5, of random 64-bit w(p,e). Equal signatures are
# then verified exactly.
import numpy as np, sys, math
N=int(float(sys.argv[1])); T=N+6
rng=np.random.default_rng(5)
sv=np.ones(T+1,bool); sv[:2]=False
for i in range(2,int(T**.5)+1):
    if sv[i]: sv[i*i::i]=False
h=np.zeros(T+1,np.uint64)
for p in np.nonzero(sv)[0]:
    p=int(p)
    if p<5: continue
    q=p; prev=np.uint64(0)
    while q<=T:
        w=np.uint64(rng.integers(1,2**63,dtype=np.uint64))
        h[q::q]+=w-prev      # element exactly divisible by p^e ends with w(p,e)
        prev=w; q*=p
c=np.concatenate(([np.uint64(0)],np.cumsum(h[1:],dtype=np.uint64)))
S=c[5:N+5]-c[0:N]            # S[a-1] for a=1..N : block a..a+4
o=np.argsort(S,kind='stable'); Ss=S[o]
eq=np.nonzero(Ss[1:]==Ss[:-1])[0]; eqs=set(eq.tolist())
def rough(a):
    P=math.prod(range(a,a+5))
    while P%2==0: P//=2
    while P%3==0: P//=3
    return P
dis=[];ov=[]
for i in eq:
    i=int(i)
    if i-1 in eqs: continue
    j=i
    while j in eqs: j+=1
    run=sorted(int(x)+1 for x in o[i:j+1])
    for x in run:
        for y in run:
            if y>x and rough(x)==rough(y): (dis if y>=x+5 else ov).append((x,y))
print("N =",N,"overlapping pairs:",ov)
print("DISJOINT pairs:",dis)
