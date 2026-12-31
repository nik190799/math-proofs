# Tests of Section 6.7 on real sets of points, with n points in place of N wherever a formula contains N.   usage: test_sets.py cert.json      needs the programs models and second6
# (1) the line sums (2) to (5), (2) the facts (F1) to (F7), (F9) and (G1) to (G4), counted from their definitions, (3) the rooted facts (Lemma 20), (4) for the sets with at most 25 points the mean of v over all subsets of six points is at most the bound from the
# line sums, and the mean of the squares is not negative, (5) models and second6 give the same v on all these subsets, for the N of the certificate; for the three larger sets on a sample of 40000 subsets.
import sys,json,cmath,math,random,copy,subprocess,itertools as I
from collections import Counter,defaultdict
from fractions import Fraction as F
from certificate import facts,used,numbers,SIZE
import second
z=json.load(open(sys.argv[1])); rnd=random.Random(1); u=cmath.exp(1j*math.pi/6); om=u*u; g5=[cmath.exp(.4j*math.pi*k) for k in range(5)]
SETS={'25 points of Section 2':[0j]+[u**k for k in range(12)]+[u**k*(u-1) for k in range(12)],
 'triangular lattice, 19 points':[x+y*om for x in range(-2,3) for y in range(-2,3) if abs(x+y*om)<2.01],
 'square lattice, 16 points':[complex(x,y) for x in range(4) for y in range(4)],
 'two pentagons with centre':g5+[1.618033988749895*g for g in g5]+[0j],
 'regular 15-gon':[cmath.exp(2j*math.pi*k/15) for k in range(15)],
 'mirror line with 6 points and 5 pairs':[complex(0,t) for t in (0,1,3,7,12,20)]+[complex(s*a,b) for a,b in ((1,2),(2,5),(3,1),(4,9),(5,4)) for s in (1,-1)],
 'hexagon, centre and apexes':[0j]+[om**k for k in range(6)]+[om**k*(1+om) for k in range(6)],
 'rows of 10 points':[complex(x,y) for x in range(10) for y in (0,1,3)],
 'hexagonal disc, 37 points':[x+y*om for x in range(-3,4) for y in range(-3,4) if abs(x+y*om)<3.01],
 'regular 30-gon with centre':[0j]+[cmath.exp(2j*math.pi*k/30) for k in range(30)],
 'random':[complex(rnd.random(),rnd.random()) for _ in range(12)]}
E6=list(I.combinations(range(6),2)); occ=Counter(); tight=Counter()
def run(p,text,rows): open('count_sets.txt','w').write('\n'.join(' '.join(map(str,r)) for r in rows)+'\n'); r=subprocess.run(['./'+p,'eval','count_sets.txt'],input=text,text=True,capture_output=True); assert r.returncode==0,r.stdout[:200]; return [float(l.split()[0]) for l in r.stdout.splitlines()]
def norm(t): m={}; return tuple(m.setdefault(x,len(m)) for x in t)
other=second.numbers()[0]; other=' '.join(map(str,other)); npat=ncond=ntight=0; seen=set(); act=set(); full=set()
for name,P in SETS.items():
    n=len(P); R=range(n); v=sorted((abs(P[i]-P[j]),i,j) for i in R for j in range(i)); D=[[-1]*n for _ in R]; q=0; last=v[0][0]
    for x,i,j in v:                      # numbers of the distances; equal means equal up to 1e-9
        if x-last>1e-9: assert x-last>1e-7; q+=1
        last=x; D[i][j]=D[j][i]=q
    line=defaultdict(list); through={}
    for b,c in I.combinations(R,2): line[tuple(a for a in R if D[a][b]==D[a][c]),round(cmath.phase((P[c]-P[b])**2)%(2*math.pi-1e-7),6),round((((P[c]-P[b])/abs(P[c]-P[b])).conjugate()*(P[b]+P[c])/2).real**2,6)].append((b,c))
    through={frozenset(a for a in R if abs(((P[c]-P[b]).conjugate()*(P[a]-P[b])).imag)<1e-9) for b,c in I.combinations(R,2)}
    M={}                                 # line -> (m,k); lines through two points and lines with a pair
    for (on,_,_),pr in line.items():
        key=frozenset(on) if len(on)>=2 else ('pair',pr[0]); M[key]=(len(on),M.get(key,(0,0))[1]+len(pr)) if len(on)>=2 else (len(on),len(pr))
    for l in through: M.setdefault(l,(len(l),0))
    st=list(M.values()); C=F(n*(n-1),2); L=lambda f:sum((F(f(m,k)) for m,k in st),F(0))/C; mc=max(sum(D[a][x]==r for x in R) for a in R for r in set(D[a])-{-1}); ml=max(m for m,k in st)
    al=sum(F(sum(D[a][b]==D[a][c] for a in R)) for b,c in I.combinations(R,2))/C
    assert L(lambda m,k:k)==1 and L(lambda m,k:m*k)==al and L(lambda m,k:m*(m-1)//2)==1 and sum(m-3 for m,k in st if m>=2)<=-3 and ml<=10 and mc<=34
    # (2): the counts over ordered choices of different points of S
    N=[0]*14; O=list(I.permutations(R,2))
    for b,c in O:
        l=D[b][c]; V=[x for x in R if x!=b and x!=c]; A=[x for x in V if D[x][b]==D[x][c]]; B_=[x for x in V if D[x][b]==l]; Cc=[x for x in V if D[x][c]==l]
        N[0]+=len(B_); N[1]+=sum(D[x][y]==l for x in V for y in V if x!=y); N[2]+=sum(x!=y for x in B_ for y in Cc); N[3]+=len(set(B_)&set(Cc)); N[4]+=len(set(A)&set(B_)); N[5]+=len(A)*(len(A)-1)
        N[6]+=sum(x!=y for x in A for y in B_); N[7]+=sum(x!=y and D[b][x]==D[b][y] for x in A for y in A); N[8]+=sum(x!=y and D[c][x]==D[c][y] for x in B_ for y in B_)
        N[9]+=sum(x!=y and D[b][x]==D[c][y] and D[b][y]==D[c][x] and D[b][x]!=D[b][y] for x in V for y in V); N[10]+=sum(x!=y and D[b][y]==D[x][y]==D[c][x] for x in B_ for y in Cc)
        for x in V:
            for y in V:
                if x!=y and D[b][x]==D[c][y] and D[b][y]==D[c][x] and D[b][x]!=D[b][y]: side=l in (D[b][x],D[b][y]); N[11]+=D[x][y]==l and not side; N[12]+=D[x][y]==l and side; N[13]+=D[b][x]==l
    size=[3,4,4,3,3]+[4]*9; from math import perm
    pr=[F(N[i],perm(n,size[i])) for i in range(14)]; T=facts(n,F(z['a0'])); ch=[60,45,360,20,120]+[360]*9
    for f,(d,c0,h) in T.items():
        l=sum(pr[i]*ch[i]*a for i,a in d.items()); r=c0+L(h); assert l<=r,(name,f,float(l),float(r)); occ[f]+=any(pr[i] for i in d); tight[f]+=l==r
    # (3)
    H=defaultdict(list)
    for q,c in enumerate(z['rooted']): H[tuple(c[0])].append((q,c))
    for s in (3,4,5):
        W=I.permutations(R,s) if n<=12 or s<5 else (rnd.sample(R,s) for _ in range(60000)); cd=list(I.combinations(range(s),2))
        for t in W:
            sg=norm([D[t[i]][t[j]] for i,j in cd])
            for q,(_,a,b,c,_) in H.get(sg,()):
                def cond(w,a): return a<0 or (D[w][t[a>>3]]==D[w][t[a&7]] if a<64 else D[w][t[(a-64)>>4]]==D[t[cd[sg.index((a-64)&15)][0]]][t[cd[sg.index((a-64)&15)][1]]])
                k=sum(cond(w,a) and cond(w,b) for w in R if w not in t); assert k<=c,(name,q); seen.add(q); npat+=1
                if k: act.add(q)
                if k==c: full.add(q)
    # (4), (5)
    every=n<=25; K=Counter(norm([D[s[i]][s[j]] for i,j in E6]) for s in (I.combinations(R,6) if every else (rnd.sample(R,6) for _ in range(40000)))); rows=list(K); w=[K[x] for x in rows]; tot=sum(w)
    z0=copy.deepcopy(z); 
    for b in [z0['squares']['triple'],z0['squares']['pair']]+z0['squares']['four']: b['L']=[[0]*len(l) for l in b['L']]
    v1=sum(x*y for x,y in zip(run('models',numbers(z,n),rows),w))/tot; v0=sum(x*y for x,y in zip(run('models',numbers(z0,n),rows),w))/tot
    bound=float(sum(y*(t[1]+L(t[2])) for t,y in used(z,n))); assert not every or (v1<=bound+1e-9 and v0-v1>=-1e-9)
    a=run('models',numbers(z,z['N']),rows); b=run('second6',other,rows); d=max(abs(x-y) for x,y in zip(a,b)); assert d<1e-9
    print('%-38s n %d, alpha %.3f, at most %d on a line and %d on a circle about a point of the set; six-point subsets %d, of %d kinds; mean of v %.4f <= %.4f, mean of the squares %.5f; two programs differ by at most %.0e'%(name,n,al,ml,mc,tot,len(K),v1,bound,v0-v1,d),flush=True)
print('facts: number of sets in which one of their events occurs',dict(occ),', with equality',dict(tight))
print('rooted facts: %d of the patterns occur (%d tuples), the conditions of %d, %d bounds are attained'%(len(seen),npat,len(act),len(full)))
ok=len(occ)==12 and len(seen)>=200 and len(act)>=150 and len(full)>=20; print('CLOSED: all inequalities hold' if ok else 'NOT CLOSED: too few cases'); sys.exit(not ok)
