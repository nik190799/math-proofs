# Tests for Section 5: (1) Lemma 22, by exact enumeration of all orders of the blocks; (2) the step from Melchior's inequality to the bound for K (Lemma 19) on
# random line systems; (3) the two-halves rule on the 25 points of ring25.py: six points drawn with repetition always give a model, and the counts for i and d are right.
# Prints how often each case occurred and fails if one never occurs.
import itertools as I, random, collections, math, sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from test_counts import Ring,sub
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
from fractions import Fraction as F
random.seed(80); n1=n2=0; worst=9
for _ in range(400):
    k=random.randint(2,6); c=[random.randint(1,6) for _ in range(k)]; M=sum(c); s=c[0]+c[1]
    for h in range((s+1)//2,M//2+1):
        if F(s,2)>M-h: continue
        same=F(0); perms=list(I.permutations(range(1,k)))
        cnt=lambda d:max(0,h-d)+max(0,h-(M-d))
        for o in perms:
            pos=c[0]
            for b in o:
                if b==1: break
                pos+=c[b]
            same+=F(sum(cnt(pos+j-i) for i in range(c[0]) for j in range(c[1])),c[0]*c[1])
        P=2*same/len(perms)/M; g=2*(h-F(s,2))**2/((M-s)*F(M)) if M>s else None
        if g is not None: assert P>=g,(c,h); n1+=1; worst=min(worst,P/g if g else 9)
        if c[0]>1:
            P=2*F(sum(cnt(abs(i-j)) for i in range(c[0]) for j in range(c[0]) if i!=j),c[0]*(c[0]-1))/M; assert P>=2*(h-F(c[0]+1,3))/M; n2+=1
print('Lemma 22: x and y on different circles, exact cases',n1,'smallest ratio true/bound %.4f'%worst,'; on the same circle',n2)
# random line systems with m<=6 obeying Melchior and sum C(m,2)=C
kt=kp=0; tight=9
for _ in range(60000):
    t={m:random.choice([0,0,random.randint(0,60)]) for m in range(3,7)}; t[2]=3+sum((m-3)*t[m] for m in t)+random.choice([0,0,random.randint(0,99)])
    C=sum(m*(m-1)//2*v for m,v in t.items())
    w={m:random.random()**3*(m>2 or random.random()<.5) for m in range(2,7)}; tot=sum(w[m]*t[m] for m in t); extra=random.choice([0,0,.3])   # share of pairs on lines with 0 or 1 points
    if tot==0: continue
    if random.random()<.4: w={m:max(0,m-2)/(18,12,7,3)[6-m]*1.0 if m>2 else 0 for m in w}; tot=sum(w[m]*t[m] for m in t)
    if tot==0: continue
    al=sum(m*w[m]*t[m] for m in t)/tot*(1-extra)+extra*random.choice([0,1]); K2=C*(sum(w[m]**2*t[m] for m in t)/tot**2*(1-extra)**2)
    r=1.125*max(al-2,0)**2
    assert K2>=r-1e-9,(t,w,al,K2,r); kt+=1; kp+=r>1
    if r>1: tight=min(tight,K2/r)
print('bound for K on random line systems:',kt,', of these with a positive bound:',kp,'smallest sum k^2/(C*bound) %.4f'%tight)
# the 25 points
need(min(n1,n2,kt,kp)>0,'a case never occurred')
R=Ring(12); P=[(0,0,0,0)]+R.Z+[R.mul(z,sub(R.Z[1],R.Z[0])) for z in R.Z]; N=len(set(P)); need(N==25,'points')
D=[[R.mul(sub(p,q),R.conj(sub(p,q))) if p!=q else None for q in P] for p in P]
for h in (7,9,11):
    A=[]
    for p in range(N):
        bl=collections.defaultdict(list)
        for x in range(N):
            if x!=p: bl[D[p][x]].append(x)
        b=list(bl.values()); random.shuffle(b); [random.shuffle(z) for z in b]; o=sum(b,[]); r=random.randrange(24); o=o[r:]+o[:r]; q=[0]*N
        for x in o[:h]: q[x]=1
        for x in o[h:2*h]: q[x]=2
        A.append(q)
    def b3(t):
        a,b,c=sorted(t)
        if a==c: return True
        if a==b: return A[a][c]==0
        if b==c: return A[b][a]==0
        return D[a][b]==D[a][c] or D[a][b]==D[b][c] or D[a][c]==D[b][c]
    B3={t:b3(t) for t in I.product(range(N),repeat=3)}
    def b4(t):
        if any(B3[x] for x in I.combinations(t,3)): return False
        a,b,c,e=sorted(t); m=len({a,b,c,e})
        if m==4: return D[a][b]==D[c][e] or D[a][c]==D[b][e] or D[a][e]==D[b][c]
        if m==2: assert a==b and c==e; return True          # x,x in the same half of p, and p,p in the same half of x: consistent from both sides
        for p in (a,b,c):
            if (a,b,c,e).count(p)==2: x,y=[z for z in (a,b,c,e) if z!=p]; return A[p][x]==A[p][y]
    pat=collections.Counter(); n=0
    for _ in range(20000):
        m=random.choice([6,5,4,3,3]); base=random.sample(range(N),m); t=base+[random.choice(base) for _ in range(6-m)]; random.shuffle(t)
        T={c for c in I.combinations(range(6),3) if B3[tuple(t[i] for i in c)]}; Q={c for c in I.combinations(range(6),4) if b4([t[i] for i in c])}
        for q in Q: assert not any(set(x)<=set(q) for x in T)
        for f in I.combinations(range(6),5): assert any(set(x)<=set(f) for x in T) or any(set(x)<=set(f) for x in Q)
        pat[tuple(sorted(collections.Counter(t).values(),reverse=True))]+=1
    rep3=sum(B3[t] for t in B3 if len(set(t))<3); assert rep3==N+3*N*(N-1-2*h)
    r4=sum(math.factorial(4)//math.prod(math.factorial(z) for z in collections.Counter(t).values()) for t in I.combinations_with_replacement(range(N),4) if len(set(t))<4 and b4(t))
    B=sum(A[p][x]==A[p][y]>0 and B3[p,x,y] for p in range(N) for x in range(N) for y in range(N) if len({p,x,y})==3)
    assert r4<=6*(2*N*h*(h-1)-B)+6*N*h
    print('25 points, h =',h,'| six points with these multiplicities, all of them models:',dict(pat),'| triples with a repetition',rep3,'= N+3N(N-1-2h) | bad fours with a repetition',r4,'<=',6*(2*N*h*(h-1)-B)+6*N*h)
    need(len(pat)==7 and rep3>0 and r4>0 and B>0,'a case never occurred')
print('CLOSED: no failure, every case occurred')
