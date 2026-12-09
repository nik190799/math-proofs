# Erdos 677: look for ANY same-k collision lcm(n+1..n+k) = lcm(m+1..m+k), m >= n+k,
# for all 3 <= k <= KMAX and n <= N at once.
# Trick: the lcm of a block is determined by the set of prime powers q having a multiple in it.
# Prime powers q <= k always do. For q > k at most one multiple fits, so with random 64-bit weights
# w(q):  H_k(n) = sum_{i=1..k} g_k(n+i),  g_k(j) = sum of w(q) over prime powers q | j, q > k.
# Equal lcm  =>  equal H (always); equal H => equal lcm except with probability ~2^-64 (then verified exactly).
import numpy as np, sys, math
N=int(float(sys.argv[1])); KMAX=int(sys.argv[2]); T=N+KMAX+1
rng=np.random.default_rng(677)
sieve=np.ones(T+1,bool); sieve[:2]=False
for i in range(2,int(T**.5)+1):
    if sieve[i]: sieve[i*i::i]=False
primes=np.nonzero(sieve)[0]
G=np.zeros(T+1,np.uint64); small={}
for p in primes:
    q=int(p)
    while q<=T:
        w=np.uint64(rng.integers(1,2**63,dtype=np.uint64))
        G[q::q]+=w
        if q<=KMAX: small[q]=w
        q*=int(p)
g=G.copy(); found=0
def L(n,k): return math.lcm(*range(n+1,n+k+1))
for k in range(2,KMAX+1):
    if k in small: g[k::k]-=small[k]          # prime power k is now "always present"
    if k<3: continue
    c=np.concatenate(([np.uint64(0)],np.cumsum(g[1:],dtype=np.uint64)))   # c[j]=sum g[1..j]
    H=c[k:k+N+1]-c[0:N+1]                      # H[n], n=0..N
    o=np.argsort(H,kind='stable'); Hs=H[o]
    eq=np.nonzero(Hs[1:]==Hs[:-1])[0]
    eqs=set(eq.tolist())
    for i in eq:
        if int(i)-1 in eqs: continue            # start of a run of equal hashes only
        j=int(i)
        while j in eqs: j+=1
        run=sorted(int(x) for x in o[int(i):j+1])
        run=[x for x in run if x>=1]
        if run and run[-1]>=run[0]+k:           # any two members at distance >= k
            for a in run:
                for b in run:
                    if b>=a+k and L(a,k)==L(b,k):
                        found+=1; print("COLLISION k=%d n=%d m=%d"%(k,a,b),flush=True)
    print("k=%d: equal-hash adjacent pairs %d (overlapping ones are expected)"%(k,len(eq)),flush=True) if k%10==0 or k<8 else None
print("done N=%d KMAX=%d non-overlapping collisions found: %d"%(N,KMAX,found))
