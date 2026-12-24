#!/usr/bin/env python3
"""Exact checker (standard library only) for m_3(5,b) >= 13 b^3/27.   python3 check.py            (structure + every certificate)
                                                                     python3 check.py F2 load1   (selected ones)
Everything (hitting sets, polynomials, dual weights, constraints) is rebuilt here from the definitions; only the
dual multipliers mu (certs/mu.json) and the sum-of-squares data (certs/*.json.gz) are read.
A certificate states  target = AVERAGE over the group G of  sum_j mult_j * b_j^T B_j b_j,  mult_j a product of
constraints that are >= 0 on the region, B_j positive definite."""
import sys,json,gzip,os,time
from fractions import Fraction as F
from itertools import combinations,permutations
from math import lcm
if not __debug__: sys.exit('run without -O: the checks are assertions')
def nofloat(s): raise ValueError('floating point number in a data file: '+s)
HERE=os.path.dirname(os.path.abspath(__file__))+'/certs/'
PTS='12345';SING=list(PTS);PAIR=[a+b for a,b in combinations(PTS,2)];TRI=[''.join(t) for t in combinations(PTS,3)]
FAMS={'F0':[], 'F1':['123'],'F2':['123','124'],'F3':['123','124','125'],'F4':['123','124','134'],'F5':['123','124','134','234']}
def famtypes(tr): return [p for p in PAIR if all(set(p)&set(t) for t in tr)]+tr
LOADS={'load0':('1','2','3'),'load1':('45','1','2'),'load2':('12','13','4'),'load3':('12','13','14')}
MUS={'mu5':('12','3','4','5'),'mu6':('12','13','4','5'),'mu7':('12','13','14','5'),'mu8':('12','13','14','15')}
PERM=[dict(zip(PTS,p)) for p in permutations(PTS)]
act=lambda g,A:''.join(sorted(g[c] for c in A))
actm=lambda g,m:tuple(sorted(act(g,A) for A in m))
covers=lambda Q:len(set(''.join(Q)))==5
def minimal(T):   # minimal hitting sets of 4 or 5 distinct types; also returns hitting triples
    h3=[Q for Q in combinations(T,3) if covers(Q)]
    assert not any(covers(Q) for k in(1,2) for Q in combinations(T,k))
    return h3,[tuple(sorted(Q)) for k in(4,5) for Q in combinations(T,k) if covers(Q) and not any(covers(Q[:i]+Q[i+1:]) for i in range(k))]
def mul(p,q):
    r={}
    for m,c in p.items():
        for n,d in q.items():
            k=tuple(sorted(m+n));r[k]=r.get(k,0)+c*d
    return r
def structure():
    ok=lambda S:all(len(set(''.join(U)))-len(U)<=2 for k in range(1,len(S)+1) for U in combinations(S,k))
    allT=[''.join(c) for k in(2,3,4,5) for c in combinations(PTS,k)]
    one=[A for A in allT if ok([A])];assert one==PAIR+TRI
    # three or more types always satisfy |union|-|S|<=5-3=2, so the condition is pairwise: maximal families = maximal cliques
    adj={A:{B for B in one if B!=A and ok([A,B])} for A in one};cl=[]
    def bk(R,P,X):
        if not P and not X: cl.append(R)
        for v in sorted(P): bk(R|{v},P&adj[v],X&adj[v]);P=P-{v};X=X|{v}
    bk(frozenset(),set(one),set())
    known={frozenset(act(g,A) for A in famtypes(t)) for t in FAMS.values() for g in PERM}
    assert set(cl)==known
    base=None
    for t in FAMS.values():    # minimal 4-/5-hitting sets never use a triple
        _,mins=minimal(SING+famtypes(t));assert all(len(A)<3 for Q in mins for A in Q)
    print('structure: %d maximal families, 6 up to symmetry; no triple type in a minimal 4- or 5-set'%len(cl))
def load_mu():
    MU={}
    for Q,p in json.load(open(HERE+'mu.json'),parse_float=nofloat,parse_constant=nofloat):
        p={tuple(sorted(m)):F(c) for m,c in p}
        for g in PERM:
            q=actm(g,Q);r={actm(g,m):c for m,c in p.items()}
            assert MU.setdefault(q,r)==r    # well defined, S5-equivariant
    _,mins=minimal(SING+PAIR);assert set(mins)==set(MU);assert len(mins)==66
    return MU
def target(name,MU):
    """polynomial, constraints name->poly (>=0 on region)"""
    if name in FAMS:
        T=famtypes(FAMS[name]);sub={A:{(A,):1} for A in T}
        for i in PTS:
            sub[i]={():1}
            for A in T:
                if i in A: sub[i][(A,)]=-1
        cache={():{():1}}
        def ex(m):
            if m not in cache: cache[m]=mul(ex(m[:-1]),sub[m[-1]])
            return cache[m]
        h3,mins=minimal(SING+T);f={():F(-13,27)}
        for Q in h3:
            for m,c in ex(tuple(sorted(Q))).items(): f[m]=f.get(m,0)+c
        for Q in mins:
            mu={}
            for m,c in MU[Q].items():
                if all(A in sub for A in m):
                    for n,d in ex(m).items(): mu[n]=mu.get(n,0)+c*d
            for m,c in mul(ex(Q),mu).items(): f[m]=f.get(m,0)+c
        return f,sub,T
    T=SING+PAIR;con={A:{(A,):1} for A in T}
    for i in PTS:
        con['u'+i]={():1}
        for A in T:
            if i in A: con['u'+i][(A,)]=-1
    if name in MUS: return dict(MU[tuple(sorted(MUS[name]))]),con,T
    P=set(LOADS[name]);f={():F(1)}
    for Q in MU:
        if P<=set(Q):
            for m,c in mul({tuple(A for A in Q if A not in P):-1},MU[Q]).items(): f[m]=f.get(m,0)+c
    return f,con,T
def check(name,MU):
    t0=time.time();f,con,T=target(name,MU);f={m:c for m,c in f.items() if c}
    C=json.load(gzip.open(HERE+name+'.json.gz','rt'),parse_float=nofloat,parse_constant=nofloat)
    if name in FAMS: assert C['target']['types']==T
    cls={a:i for i,B in enumerate(C['group']) for a in map(str,B)}
    G=[g for g in PERM if all(cls.get(a,a)==cls.get(g[a],g[a]) for a in PTS)]
    Tset=set(T);assert all({act(g,A) for A in T}==Tset for g in G)
    canon={}
    def can(m):
        if m not in canon:
            o={actm(g,m) for g in G};r=min(o)
            for q in o: canon[q]=r
        return canon[m]
    for g in G: assert all(f.get(actm(g,m),0)==c for m,c in f.items())   # target is G-invariant (region is, too)
    # cached distinct denominators
    ents=[[F(s) for s in b['B']] for b in C['blocks']]
    D=1
    for e in ents:
        for v in e: D=lcm(D,v.denominator)
    tot={}
    for b,e in zip(C['blocks'],ents):
        n=len(b['basis']);assert len(e)==n*(n+1)//2 and all(type(v) is str for v in b['B'])
        assert len(b['L'])==n and all(len(r)==i+1 and all(type(v) is int for v in r) for i,r in enumerate(b['L'])),'L must be a lower triangular integer matrix'
        assert all(type(c) is int and all(type(a) is str for a in m) for q in b['basis'] for m,c in q)
        # positive definiteness: B - L L^T strictly diagonally dominant
        S=1<<80;L=b['L'];it=iter(e);R=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i,n):
                v=next(it);R[i][j]=R[j][i]=v.numerator*S//v.denominator-sum(x*y for x,y in zip(L[i],L[j]))
        for i in range(n): assert R[i][i]-1>sum(abs(R[i][j])+1 for j in range(n) if j!=i),'not PD'
        bas=[[(tuple(m),c) for m,c in q] for q in b['basis']]
        g={():1}
        assert len(b['mult'])<=2
        for c in b['mult']: g=mul(g,con[c])
        q={};it=iter(e)
        for i in range(n):
            for j in range(i,n):
                v=next(it);v=v.numerator*(D//v.denominator)*(1 if i==j else 2)
                if v:
                    for m1,c1 in bas[i]:
                        w=v*c1
                        for m2,c2 in bas[j]:
                            k=m1+m2;q[k]=q.get(k,0)+w*c2
        for m,c in q.items():
            for n2,d in g.items():
                k=can(tuple(sorted(m+n2)));tot[k]=tot.get(k,0)+c*d
    want={}
    for m,c in f.items(): k=can(m);want[k]=want.get(k,0)+c
    for k in set(tot)|set(want): assert F(tot.get(k,0),D)==want.get(k,0),('identity fails',k)
    extra=''
    if name in FAMS: extra=equality(C,T,G)
    print('%s: OK, target %s0 on the region; degree %d, %d blocks, largest %d%s  (%.0fs)'%(name,'>=',max(map(len,f)),len(ents),max(len(b['basis']) for b in C['blocks']),extra,time.time()-t0),flush=True)
def equality(C,T,G):
    """G-translates of the sigma_0 basis span ALL polynomials of degree <=3 vanishing at the K4 points of the family
    (rank mod p). B_0 is PD, so target(x)=0 forces all of these to vanish at x, i.e. x is a K4 point."""
    p=(1<<61)-1;Z=[]
    for i in PTS:
        K=[A for A in PAIR if i not in A]
        if set(K)<=set(T): Z.append(set(K))
    N=0
    for d in range(4):
        N+=[1,10,55,220][d]
    assert len(T)==10
    piv={};rk=0
    for b in C['blocks']:
        if b['mult']: continue
        for q in b['basis']:
            assert all(len(m)<=3 for m,c in q)
            for K in Z: assert sum(F(c,3**len(m)) for m,c in q if set(m)<=K)==0
            for g in G:
                r={}
                for m,c in q:
                    k=actm(g,m);r[k]=(r.get(k,0)+c)%p
                while r:
                    k=min(r)
                    if k not in piv:
                        iv=pow(r[k],-1,p);piv[k]={a:v*iv%p for a,v in r.items()};rk+=1;break
                    c=r[k]
                    for a,v in piv[k].items():
                        w=(r.get(a,0)-c*v)%p
                        if w: r[a]=w
                        else: r.pop(a,None)
    assert rk==N-len(Z),(rk,N,len(Z))
    return '; zeros exactly the %d K4 points'%len(Z)
if __name__=='__main__':
    t0=time.time();MU=load_mu();names=sys.argv[1:]
    if not names:
        structure();names=list(LOADS)+list(MUS)+list(FAMS)
    c=MU[tuple('12345')];assert set(c)=={()} and c[()]>=0   # mu of the 5-singleton set is a nonnegative constant
    print('mu(1,2,3,4,5) =',c[()])
    for n in names: check(n,MU)
    if not sys.argv[1:]: print('ALL OK: m_3(5,b) >= 13 b^3/27 for every b, equality only at K4 (%.0fs)'%(time.time()-t0))
