"""Tests for "Upper bounds for multicolour Ramsey numbers of odd cycles".

Usage: python3 -I cycles_odd.py      (standard library only, a few seconds)

This program is NOT part of the proof and proves nothing. It tests the lemmas
on small graphs and colourings, most of them random (fixed seed):
  Lemma 1   all cycles with one chord on 4 to 10 points, all 2-colourings;
  Lemma 2   random 2-connected graphs with minimum degree 3 on 5 to 11 points;
  Lemma 3   layers of random maximal C_7-free graphs, and C_5-free graphs as an
            extra (the text needs l >= 3);
  (T')      the edge bound w^2/4 on the same graphs (T' is quoted in the text);
  Lemma 4   greedy extremal sequences, in floating point;
  Lemma 5   the number of cross edges on random and cyclic graphs;
  Lemma 6   the cuts and the count (1) on small colourings without a
            monochromatic C_{2l+1}. The sizes are far below the range of l in
            Theorem A, so this tests the bookkeeping and not the theorem;
  Theorems A, B, C   the arithmetic of the constants for k <= 40.
Each group also runs with a PLANTED wrong statement; the program must notice it.
The exit code is 0 if every check passed and every planted fault was noticed.
"""
import itertools,random,math,sys
from fractions import Fraction as Fr
random.seed(5)
problems=[]
def verdict(name,failures,planted):
    """failures: found for the true statement (must be 0); planted: found for the wrong one (must be > 0)"""
    ok=failures==0 and planted>0
    print(f"{'ok  ' if ok else 'FAIL'} {name}: failures {failures}, planted fault noticed {planted} times")
    if not ok: problems.append(name)

print("== Lemma 1: paths with j edges between the two colours in a cycle with a chord")
def bichrom(adj,m,col,j):
    def go(v,used,d,c):
        if d==j: return col>>v&1!=c
        return any(go(u,used|1<<u,d+1,c) for u in adj[v] if not used>>u&1)
    return any(go(v,1<<v,0,col>>v&1) for v in range(m))
bad=plant=0
for m in range(4,11):
    for a in range(2,m//2+1):
        adj=[[(i+1)%m,(i-1)%m] for i in range(m)];adj[0].append(a);adj[a].append(0)
        for col in range(1,2**(m-1)):           # the last point is blue; both colours used
            for j in range(1,m):
                if not bichrom(adj,m,col,j):
                    if j%2: bad+=1
                    else: plant+=1
verdict("Lemma 1 (planted: j even)",bad,plant)

print("== Lemma 2: a cycle with a chord of length at least min(|F|,2d), here d = 3")
def connected(adj,mask):
    seen=front=mask&-mask
    while front:
        b=front&-front;front^=b;x=adj[b.bit_length()-1]&mask&~seen;seen|=x;front|=x
    return seen==mask
def chorded(adj,n,L):
    """is there a cycle of length at least L with a chord?"""
    def go(s,v,path,used):
        if len(path)>=max(L,4) and adj[v]>>s&1 and sum(bin(adj[x]&used).count('1') for x in path)>2*len(path): return True
        c=adj[v]&~used&~((1<<(s+1))-1)
        while c:
            b=c&-c;c^=b;u=b.bit_length()-1
            if go(s,u,path+[u],used|b): return True
        return False
    return any(go(s,s,[s],1<<s) for s in range(n))
bad=plant=cnt=0
while cnt<20000:
    n=random.randint(5,11);adj=[0]*n;E=list(itertools.combinations(range(n),2))
    if random.random()<.5:                       # nearly bipartite graphs are the extreme ones
        h=random.randint(3,max(3,n//2));E=[e for e in E if (e[0]<h)!=(e[1]<h) or random.random()<.1]
    random.shuffle(E)
    for u,v in E: adj[u]|=1<<v;adj[v]|=1<<u
    for u,v in E:
        if min(bin(adj[u]).count('1'),bin(adj[v]).count('1'))>3: adj[u]^=1<<v;adj[v]^=1<<u
    if min(bin(x).count('1') for x in adj)<3 or not all(connected(adj,(1<<n)-1-(1<<i)) for i in range(n)): continue
    cnt+=1;bad+=not chorded(adj,n,min(n,6));plant+=n>6 and not chorded(adj,n,7)
verdict(f"Lemma 2 on {cnt} graphs (planted: length 2d+1)",bad,plant)

def hasodd(adj,n,L):
    # cycle of length exactly L ?
    def ext(s,v,used,d):
        if d==L: return adj[v]>>s&1
        c=adj[v]&~used&~((1<<s)-1)
        while c:
            b=c&-c;c^=b;u=b.bit_length()-1
            if ext(s,u,used|b,d+1): return True
        return False
    return any(ext(s,s,1<<s,1) for s in range(n))
def edges(adj,mask):
    return sum(bin(adj[v]&mask).count('1') for v in range(len(adj)) if mask>>v&1)//2
def layers(adj,v,mask):
    L=[1<<v];seen=1<<v
    while True:
        nx=0
        for u in range(len(adj)):
            if L[-1]>>u&1: nx|=adj[u]
        nx&=mask&~seen
        if not nx: return L
        L.append(nx);seen|=nx
def freegraph(n,l,kind):
    adj=[0]*n
    def add(a,b):
        adj[a]|=1<<b;adj[b]|=1<<a
    def rem(a,b):
        adj[a]&=~(1<<b);adj[b]&=~(1<<a)
    if kind: # planted cliques K_{2l} first
        P=list(range(n));random.shuffle(P)
        for i in range(0,n-2*l+1,2*l-(kind==2)):
            for a,b in itertools.combinations(P[i:i+2*l],2): add(a,b)
        if hasodd(adj,n,2*l+1): return None
    E=list(itertools.combinations(range(n),2));random.shuffle(E)
    for a,b in E:
        if not adj[a]>>b&1:
            add(a,b)
            if hasodd(adj,n,2*l+1): rem(a,b)
    return adj
def subs(m):
    s=m
    while s:
        yield s; s=(s-1)&m
def layer_test(G,l,slope):  # slope Fraction; returns number of violating layers, max ratio
    bad=0;mx=Fr(0);cnt=0
    n=len(G)
    for v in range(n):
        for h,L in enumerate(layers(G,v,(1<<n)-1)):
            if 1<=h<=l and bin(L).count('1')>1:
                cnt+=1;b=0
                for F in subs(L):
                    f=bin(F).count('1')
                    if f>1:
                        r=Fr(edges(G,F),f-1);mx=max(mx,r)
                        if r>slope:b=1
                bad+=b
    return bad,mx,cnt
print("== Lemma 3 (layers are sparse) and (T'): random maximal C_{2l+1}-free graphs")
for l,ns,rep in ((3,(8,9,10,11,12),30),(2,(6,8,10,11),30)):
    tot=b1=b2=0;mx=0;tb=0;wt=0;tf=0
    if l==3: Tb=Tf=0
    for n in ns:
        for kind in (0,1,2):
            for _ in range(rep//3):
                G=freegraph(n,l,kind)
                if G is None: continue
                a,m,c=layer_test(G,l,Fr(2*l-1,2));f,_,_=layer_test(G,l,Fr(l-1))
                tot+=c;b1+=a;b2+=f;mx=max(mx,m)
                e=edges(G,(1<<n)-1)
                if n>=4*l-1: wt+=1;tb+= 4*e>n*n
                else: tf+= 4*e>n*n
    Tb+=tb;Tf+=tf
    print(f"l={l}: {tot} layers, largest e(F)/(|F|-1) = {mx}, bound {Fr(2*l-1,2)}; {wt} graphs with w >= 4l-1")
    verdict(f"Lemma 3, l={l} (planted: l-1 in place of l-1/2)",b1,b2)
verdict("(T') (planted: w < 4l-1 allowed)",Tb,Tf)
print("== Lemma 5: a thin layer exists, and there are at most 4w^2/l^2 cross edges")
def thin(adj,l,fac):
    n=len(adj);mask=(1<<n)-1;cross=0;fail=0
    while mask:
        w=n;v=random.choice([i for i in range(n) if mask>>i&1])
        L=layers(adj,v,mask);sz=[bin(x).count('1') for x in L]+[0]*(l+2)
        ok=None;b=0
        for t in range(l):
            b+=sz[t]
            if sz[t]*sz[t+1]*l*l<=fac*4*w*b: ok=t;break
        if ok is None: return None
        B=0
        for t in range(ok+1):
            if t<len(L):B|=L[t]
        cross+=sum(bin(adj[u]&mask&~B).count('1') for u in range(n) if B>>u&1)
        mask&=~B
    return cross
def blow(m,s):
    n=m*s;return [sum(1<<(((u//s+d)%m)*s+j) for d in(1,m-1) for j in range(s)) for u in range(n)]
def gnp(n,p):
    a=[0]*n
    for i,j in itertools.combinations(range(n),2):
        if random.random()<p:a[i]|=1<<j;a[j]|=1<<i
    return a
runs=f0=f1=over=0
for l in (3,4,6,8,12):
    fam=[blow(2*l+3,s) for s in (1,2,4,8)]+[gnp(n,c/n) for n in (40,100,150) for c in (1.5,2,3)]
    for G in fam:
        for _ in range(3):
            n=len(G);runs+=1
            c=thin(G,l,1)
            if c is None: f0+=1
            elif c*l*l>4*n*n: over+=1
            if thin(G,l,Fr(1,60)) is None: f1+=1
verdict(f"Lemma 5, {runs} runs (planted: threshold divided by 60)",f0+over,f1)
print("== Lemma 4: greedy extremal sequences")
mn=9;plant=0
for l in range(1,60):
    for ge in range(-40,41):
        g=10**(ge/10)
        for tr in range(8):
            a=[1.0];b=1.0
            for t in range(l):
                x=g*b/a[-1]*(1 if tr==0 else random.choice((1,1,1.5,3)))
                a.append(x);b+=x
            mn=min(mn,b/(math.sqrt(g)*l/2+math.sqrt(3)/2)**2)
            plant+=b<=g*l*l/3
print(f"smallest b_l/(cl/2+delta)^2 = {mn:.6f}, must be at least 1")
verdict("Lemma 4 (planted: ql^2/3 in place of ql^2/4)",int(mn<1),plant)
print("== Theorems A, B, C: the constants")
bad=plant=0
def theoremC(k,l,r):                             # exact; None if the condition on l fails
    if l*l<=2**(r+3)-16: return None
    S=(k-1)*(2*l-1)+1;t=Fr(2**r)/(1-Fr(2**(r+3)-16,l*l));p=Fr(1)
    for i in range(r+1,k+1): p/=i;t+=p
    return math.factorial(k)//math.factorial(r)*S*t
for k in range(2,41):
    for eps in (1,.5,.1,.01):
        l0=math.ceil(4*2**(k/2)/math.sqrt(eps))
        for l in (l0,2*l0):
            S=(k-1)*(2*l-1)+1
            t=theoremC(k,l,k);bad+= t is None or not t<=(1+Fr(str(eps)))*2**k*S
            t=theoremC(k,max(3,l0//3),k);plant+= t is None or not t<=(1+Fr(str(eps)))*2**k*((k-1)*(2*max(3,l0//3)-1)+1)
            bad+= not (1+eps)*2**k*S+1>=2**k*l+1
    for l in (3,4,5,10,100):
        S=(k-1)*(2*l-1)+1; f=2*S
        for m in range(2,k+1): f=m*f+(k-m)*(2*l-1)+1
        bad+= not f<=theoremC(k,l,1)<Fr(2718281829,10**9)*math.factorial(k)*S
        bad+= not f>=2**k*l
verdict("constants (planted: l three times too small in Theorem A)",bad,plant)

print("== Lemma 6: cuts and count (1) on doubling colourings with random recolourings")
def path_exists(adj,a,b,L):  # path with exactly L edges from a to b
    def ext(v,used,d):
        if d==1: return bool(adj[v]>>b&1)
        c=adj[v]&~used
        while c:
            x=c&-c;c^=x
            if ext(x.bit_length()-1,used|x,d-1): return True
        return False
    return ext(a,1<<a|1<<b,L)
def doubling(k,l,moves):
    n=l*2**k;C=[[0]*n for _ in range(k)];col={}
    p=list(range(n));random.shuffle(p)
    for i,j in itertools.combinations(range(n),2):
        a,b=i//(2*l),j//(2*l);c=0 if a==b else 1+((a^b)&-(a^b)).bit_length()-1
        x,y=p[i],p[j];C[c][x]|=1<<y;C[c][y]|=1<<x;col[x,y]=col[y,x]=c
    done=0
    for _ in range(moves):
        a,b=random.sample(range(n),2);c=col[a,b];d=random.randrange(k)
        if d!=c and not path_exists(C[d],a,b,2*l):
            C[c][a]&=~(1<<b);C[c][b]&=~(1<<a);C[d][a]|=1<<b;C[d][b]|=1<<a;col[a,b]=col[b,a]=d;done+=1
    q=list(range(k));random.shuffle(q)
    return n,[C[i] for i in q],done
def cut(adj,W,l):
    """the cut of Lemma 5 in the cell W: returns two sides and list of cross edges"""
    n=len(adj);A=[adj[v]&W if W>>v&1 else 0 for v in range(n)];w=bin(W).count('1');mask=W;P=[]
    piece={}
    while mask:
        v=random.choice([i for i in range(n) if mask>>i&1]);L=layers(A,v,mask);z=[bin(x).count('1') for x in L]+[0]*(l+2);b=0;t0=None
        for t in range(l):
            b+=z[t]
            if z[t]*z[t+1]*l*l<=4*w*b:t0=t;break
        assert t0 is not None
        e=o=0
        for t in range(t0+1):
            if t<len(L):
                if t%2:o|=L[t]
                else:e|=L[t]
        P.append((e,o));mask&=~(e|o)
    best=None
    for _ in range(200):
        s=[0,0]
        for e,o in P:
            f=random.randrange(2);s[f]|=e;s[1-f]|=o
        x=0
        for e,o in P:
            B=e|o
            x+=sum(bin(A[u]&~B&s[h]).count('1') for h in (0,1) for u in range(n) if (B&s[h])>>u&1)
        x//=2
        if best is None or x<best[0]:best=(x,s)
    assert best[0]*l*l<=2*w*w,"cross bound"
    owner={}
    for i,(e,o) in enumerate(P):
        for u in range(n):
            if (e|o)>>u&1:owner[u]=i
    return best[1],owner
res=bad=plant=moved=0
for k,l,rep,mv in ((2,3,30,300),(3,3,12,150),(4,3,4,60),(2,4,6,60)):
    for _ in range(rep):
        n,C,dn=doubling(k,l,mv);moved+=dn
        cells=[((1<<n)-1,[])];Aj=[n*n];Xt=0
        for j in range(k-1):
            new=[]
            for W,ow in cells:
                if not W: continue
                s,o=cut(C[j],W,l)
                new+=[(s[0],ow+[(j,o)]),(s[1],ow+[(j,o)])]
            cells=new;Aj.append(sum(bin(W).count('1')**2 for W,_ in cells))
            bad+= 2*Aj[-1]<Aj[-2]
        S=(k-1)*(2*l-1)+1
        for W,ow in cells:
            u=bin(W).count('1')
            if not u: continue
            x=0
            for j,o in ow:
                cr=sum(1 for a in range(n) if W>>a&1 for b in range(a) if W>>b&1 and C[j][a]>>b&1 and o[a]!=o[b])
                lay=edges(C[j],W)-cr; x+=cr
                bad+= 2*lay>(2*l-1)*u          # layer edges
                plant+= 2*lay>(l-1)*(u-1)      # planted: half the slope
            Xt+=x;res+=1
            bad+= u*(u-1)/2>u*u/4+(k-1)*(l-.5)*u+x+1e-9
        bad+= Xt*l*l>(2**(k+1)-4)*Aj[-1]
print(f"{res} cells, {moved} accepted recolourings")
verdict("Lemma 6 (planted: half the bound for edges in layers)",bad,plant)
print("ALL CHECKS PASSED" if not problems else "PROBLEMS: "+"; ".join(problems))
sys.exit(1 if problems else 0)
