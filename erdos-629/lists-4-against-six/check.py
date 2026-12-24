#!/usr/bin/env python3
"""Exact checker (standard library only) for
      m_4(6,b) >= e4 * b^4  for every b >= 1,   e4 = min phi(p,q) = 0.46543364766...,
   and for the matching construction.   Usage:  python3 check.py
Everything is rebuilt from the definitions (type families, hitting sets, dual weights, dual feasibility, polynomials);
only the sum-of-squares data certs/*.json.gz are read.  Exact int / Fraction arithmetic, explicit raises."""
import sys,json,gzip,os,time
from fractions import Fraction as Fr
from itertools import combinations,permutations
from math import lcm
class Fail(Exception): pass
def need(c,msg):
    if c is not True: raise Fail(msg)
HERE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'certs')
ALL=63
OF=lambda s:sum(1<<(int(c)-1) for c in s)
NM=lambda t:''.join(str(i+1) for i in range(6) if t>>i&1)
SIZE=[bin(t).count('1') for t in range(64)]
def OR(Q):
    u=0
    for t in Q: u|=t
    return u
PERM=list(permutations(range(6)))
def img(g,t): return sum(1<<g[i] for i in range(6) if t>>i&1)
FAMS=[[OF(s) for s in f.split()] for f in (
 '12 13 23 14 24 34 15 25 35 45','12 13 23 45 46 56','12 13 23 123 14 24 34 15 25 35','12 13 23 123 14 24 124 34 15 25',
 '12 13 23 123 14 24 124 34 134 15 16','12 13 23 123 14 24 124 34 134 234','12 13 23 123 14 24 124 15 25 125 16 26 126')]
SING=[1<<i for i in range(6)]
C0=Fr(931,2000);NU=Fr(3,2)                      # 0.4655
P0,Q0=Fr(2071759,10**7),Fr(1936580,10**7)       # rational centre near the optimum
BC,Bc,Br2=Fr(465434,10**6),Fr(1,25),Fr(576,10**6)   # C', c, r^2
# ------------------------------------------------------------------ 1. families
def step_families():
    big=[t for t in range(1,64) if SIZE[t]>=2]
    good=lambda S:SIZE[OR(S)]-len(S)<=2
    one=[t for t in big if good((t,))];need(len(one)==35 and max(SIZE[t] for t in one)==3,'types')
    bad=[frozenset(S) for k in (2,3) for S in combinations(one,k) if not good(S)]     # |S|>=4: 6-4=2, automatic
    by={t:[b-{t} for b in bad if t in b] for t in one}
    free=lambda F,t:not any(b<=F for b in by[t])
    found=set()
    def rec(F,R):
        R=[t for t in R if free(F,t)]
        if not R:
            if all(t in F or not free(F,t) for t in one): found.add(F)
            return
        rec(F|{R[0]},R[1:]);rec(F,R[1:])
    rec(frozenset(),one)
    need(found=={frozenset(img(g,t) for t in F) for F in FAMS for g in PERM},'families')
    print('1. maximal type families: %d labelled, 7 up to symmetry'%len(found),flush=True)
# ------------------------------------------------------------------ 2. hitting sets
def hitting(k):
    """hitting 4-patterns and all minimal hitting patterns of size 5, 6 (none smaller than 4)"""
    T=SING+FAMS[k]
    for r in (1,2,3): need(all(OR(Q)!=ALL for Q in combinations(T,r)),'short hitting set')
    H=[Q for Q in combinations(T,4) if OR(Q)==ALL]
    M=[Q for r in (5,6) for Q in combinations(T,r) if OR(Q)==ALL and all(OR(Q[:i]+Q[i+1:])!=ALL for i in range(r))]
    need(sum(len(Q)==6 for Q in M)==1 and tuple(SING) in M,'six-pattern')
    return T,H,M
HIT={}
# ------------------------------------------------------------------ 3. pieces and dual weights
def orbit(k): return [g for g in PERM if {img(g,t) for t in FAMS[k]}==set(FAMS[k])]
MAX=lambda f:[('max',f,i) for i in range(1,7) if i!=f]
AS=[('A',e,j) for e in (1,2) for j in (3,4,5,6)]
# name: (family, group blocks, six-pattern rule, rule for centre j in 3..6 with leaves 1,2, extra constraints)
PIECE={'F0':(0,[[1,2,3,4]],'drop56',None,[('max',5,i) for i in (1,2,3,4)]),
 'F1':(1,[[1,2,3],[4,5,6]],'all',None,[]),'F2':(2,[[1,2,3],[4,5]],'all',None,[]),'F3':(3,[[1,2],[3,4]],'all',None,[]),
 'F4_1':(4,[[2,3,4],[5,6]],1,None,MAX(1)),'F4_2':(4,[[3,4],[5,6]],2,None,MAX(2)),'F4_5':(4,[[2,3,4]],5,None,MAX(5)),
 'F5':(5,[[1,2,3,4]],'all',None,[]),'F6_1':(6,[[3,4,5,6]],1,None,MAX(1)),
 'F6_3R1':(6,[[1,2],[4,5,6]],3,'const',MAX(3)+AS+[('s3le',)]),
 'F6_3R2':(6,[[1,2],[4,5,6]],3,'div',MAX(3)+AS+[('s3ge',)]),
'F6_B':(6,[[4,5,6]],'lin',None,[('B',2,3)])}
def weight(name,Q):
    """dual weight of the minimal pattern Q: (coefficient, monomial as tuple of types).
    rule 'lin': the weight is prod s_i; build() uses the smaller s1 s2 s3 (s4+s5+s6-2) (a+b+c-2 <= abc for a,b,c in [0,1])"""
    k,_,six,nu,_=PIECE[name]
    if len(Q)==6:
        return Fr(1),{'all':Q,'lin':Q,'drop56':Q[:4]}[six] if isinstance(six,str) else tuple(t for t in Q if t!=1<<(six-1))
    pr=[t for t in Q if SIZE[t]==2]
    if nu and len(pr)==2 and pr[0]&pr[1]>=4:        # pairs 1j,2j with j in 3..6
        if nu=='const': return NU,Q
        if pr[0]&pr[1]!=4: return Fr(1),tuple(t for t in Q if t!=4)      # N_Q / s_3
    return Fr(1),Q
def step_cover():
    """pieces cover every family polytope up to the family symmetry"""
    # F0: some s_f (f<=5) is largest among s_1..s_5, all f<=5 equivalent; F4: some f largest, orbits 1 | 2,3,4 | 5,6
    G=orbit(0);need({g[4] for g in G}=={0,1,2,3,4},'cover F0')
    G=orbit(4);need({g[f-1] for g in G for f in (1,2,5)}==set(range(6)),'cover F4')
    G=orbit(6);need({g[f-1] for g in G for f in (1,3)}==set(range(6)),'cover F6')
    # F6, s_3 largest: either all A(e,j) hold (then s_3<=2/3 or >=2/3) or some A(e,j) fails; all (e,j) are equivalent to (2,3)
    need({(g[1]+1,g[2]+1) for g in G}=={(e,j) for e in (1,2) for j in (3,4,5,6)},'cover F6_B')
def step_dual(name):
    """sum_{Q > P} w_Q <= N_P for every 4-pattern P of a minimal 5/6-pattern, on the whole piece"""
    k,_,six,nu,ex=PIECE[name];T,H,M=HIT[k];has=set(ex);W=[(set(Q),)+weight(name,Q) for Q in M]
    if six in ('drop56',): need(not any(t&32 for t in FAMS[k]),'s_6=1');need(all(('max',5,i) in has for i in (1,2,3,4)),'max')
    if isinstance(six,int): need(all(x in has for x in MAX(six)),'max')
    top={'drop56':5,'all':None,'lin':None}.get(six,six);n=0
    leq=lambda t,f:t==1<<(f-1) or ('max',f,t.bit_length()) in has           # s_t <= s_f known on the piece
    for P in sorted({P for Q in M for P in combinations(Q,4)}):
        n+=1;need(OR(P)!=ALL,'P hitting');U=ALL^OR(P);L={};const=Fr(0)      # load <= const + sum L[t] x_t
        def put(t,c):
            need(t not in L,'twice');L[t]=c
        for Q,c,m in W:
            if not set(P)<=Q: continue
            num=list(m);den=[]
            for t in P:
                if t in num: num.remove(t)
                else: den.append(t)
            if six=='drop56': num=[t for t in num if t!=32];den=[t for t in den if t!=32]    # s_6 = 1
            if len(Q)==6:                                   # both missing members e,f; everything is a singleton
                need(all(SIZE[t]==1 for t in num+den),'six')
                if len(num)==2 and not den: put(min(num),c)                       # s_e s_f <= s_e
                elif len(num)==1 and not den: put(num[0],c)
                elif not num and not den: const+=c
                elif len(num)==2 and len(den)==1 and den[0]==1<<(top-1): need(leq(num[1],top),'leq');put(num[0],c)   # s_e s_f/s_top <= s_e
                elif len(num)==1 and len(den)==1 and den[0]==1<<(top-1): need(leq(num[0],top),'leq');const+=c        # s_e/s_top <= 1
                else: raise Fail('six-pattern load')
            elif not den and len(num)==1: put(num[0],c)
            elif not den and not num: const+=c              # N_Q/s_3 with completion s_3
            elif len(num)==1 and den==[4]:                  # x_t / s_3 with 1/s_3 <= 3/2
                need(nu=='div' and ('s3ge',) in has,'div')
                if SIZE[num[0]]==1: need(leq(num[0],3),'leq');const+=c
                else: put(num[0],c*NU)
            else: raise Fail('load shape')
        if const:
            need(const<=1 and not L,'constant load');continue
        # a member m contained in every completion: 1 = sum_{t contains m} x_t
        okk=False
        for m in range(6):
            if not all(t>>m&1 for t in L): continue
            rest={t:1-L.get(t,0) for t in T if t>>m&1}      # 1 - load = sum rest[t] x_t
            if all(v>=0 for v in rest.values()): okk=True;break
            if set(L)=={1<<m} and L[1<<m]==NU and ('s3le',) in has and leq(1<<m,3): okk=True;break     # 3/2 s_m <= 3/2 s_3 <= 1
            neg=[t for t,v in rest.items() if v<0]
            if m<2 and len(neg)==1 and SIZE[neg[0]]==2:
                j=(neg[0]^(1<<m)).bit_length()
                if ('A',m+1,j) in has:
                    diff=dict(rest)                         # rest - A(m,j) >= 0 coefficientwise
                    for t,v in Alin(m+1,j).items(): diff[t]=diff.get(t,0)-v
                    if all(v>=0 for v in diff.values()): okk=True;break
        need(okk,('load',name,[NM(t) for t in P]))
    return n
def Alin(e,j):
    """A(e,j) >= 0 :  sum_{i in 3..6, i != j} x_ei + sum_i x_12i - (NU-1) x_ej"""
    E=1<<(e-1);d={3|1<<(i-1):Fr(1) for i in (3,4,5,6)}
    for i in (3,4,5,6): d[E|1<<(i-1)]=Fr(1) if i!=j else 1-NU
    return d
# ------------------------------------------------------------------ 4. polynomials: dict {sorted tuple of type numbers: coefficient}
def mul(p,q):
    r={}
    for m,c in p.items():
        for n,d in q.items():
            k=tuple(sorted(m+n));r[k]=r.get(k,0)+c*d
    return {k:v for k,v in r.items() if v}
def add(f,p,c=1):
    for m,v in p.items(): f[m]=f.get(m,0)+c*v
def clean(p): return {m:v for m,v in p.items() if v}
def build(name):
    k,_,_,_,ex=PIECE[name];T,H,M=HIT[k];sub={t:{(t,):Fr(1)} for t in FAMS[k]}
    for i in range(6):
        sub[1<<i]={():Fr(1)}
        for t in FAMS[k]:
            if t>>i&1: sub[1<<i][(t,)]=Fr(-1)
    memo={():{():Fr(1)}}
    def N(Q):
        if Q not in memo: memo[Q]=mul(N(Q[:-1]),sub[Q[-1]])
        return memo[Q]
    f={}
    for Q in H: add(f,N(tuple(sorted(Q))))
    for Q in M:
        c,m=weight(name,Q)
        if len(Q)==6 and PIECE[name][2]=='lin':     # s1 s2 s3 (s4+s5+s6-2) <= prod s_i
            for t in (8,16,32): add(f,N((1,2,4,t)))
            add(f,N((1,2,4)),-2)
        else: add(f,N(tuple(sorted(m))),c)
    con={}
    for t in T:
        if len(sub[t])>1 or SIZE[t]>1: con[NM(t)]=sub[t]
    for x in ex:
        p={}
        if x[0]=='max': add(p,sub[1<<(x[1]-1)]);add(p,sub[1<<(x[2]-1)],-1)
        elif x[0]=='s3le': add(p,{():1/NU});add(p,sub[4],-1)
        elif x[0]=='s3ge': add(p,sub[4]);add(p,{():1/NU},-1)
        else:
            for t,v in Alin(x[1],x[2]).items(): add(p,sub[t],v if x[0]=='A' else -v)
        p=clean(p)
        if p:
            l=lcm(*[Fr(v).denominator for v in p.values()]);con[' '.join(map(str,x))]={m:v*l for m,v in p.items()}
    return clean(f),con
def sos(name):
    t0=time.time();k,gb,_,_,_=PIECE[name];f,con=build(name)
    if name=='F0':
        C=BC;add(f,{():-C+Bc*Br2})                 # f - C' - c(|x-x0|^2 - r^2)
        for t in FAMS[0]:
            z=Q0 if t&16 else P0;add(f,{(t,t):Fr(1),(t,):-2*z,():z*z},-Bc)
    else: C=C0;add(f,{():-C})
    f=clean(f);D=json.load(gzip.open(os.path.join(HERE,name+'.json.gz'),'rt'))
    blk={a-1:i for i,B in enumerate(gb) for a in B}
    G=[g for g in PERM if all((g[a]==a if a not in blk else blk.get(g[a])==blk[a]) for a in range(6))]
    TT=set(FAMS[k]);need(all({img(g,t) for t in TT}==TT for g in G),'group')
    V=[{t:img(g,t) for t in TT} for g in G]
    act=lambda h,m:tuple(sorted([h[v] for v in m]))
    for h in V: need(all(f.get(act(h,m),0)==c for m,c in f.items()),'target not invariant')
    cset={frozenset(p.items()) for p in con.values()}
    for h in V: need({frozenset((act(h,m),c) for m,c in p.items()) for p in con.values()}==cset,'constraints not invariant')
    canon={}
    def can(m):
        r=canon.get(m)
        if r is None:
            o={act(h,m) for h in V};r=min(o)
            for q in o: canon[q]=r
        return r
    E=[[Fr(s) for s in b['B']] for b in D['blocks']];den=1
    for e in E: den=lcm(den,*[v.denominator for v in e])
    tot={};big=0
    for b,e in zip(D['blocks'],E):
        n=len(b['basis']);big=max(big,n);need(len(e)==n*(n+1)//2 and len(b['L'])==n,'size')
        # positive definite: 2^80 B = L L^T + R with R strictly diagonally dominant (floors cost at most 1 per entry)
        L=b['L'];off=[0]*n;dg=[0]*n;it=iter(e)
        for i,row in enumerate(L): need(len(row)==i+1 and all(type(v) is int for v in row),'L')
        for i in range(n):
            Li=L[i]
            for j in range(i,n):
                v=next(it);r=(v.numerator<<80)//v.denominator-sum(map(int.__mul__,Li,L[j]))
                if i==j: dg[i]=r
                else: a=abs(r)+1;off[i]+=a;off[j]+=a
        need(all(dg[i]>off[i] for i in range(n)),'not positive definite')
        bas=[[(tuple(sorted(OF(v) for v in m)),c) for m,c in q] for q in b['basis']]
        for q in bas:
            for m,c in q: need(type(c) is int and all(v in TT for v in m),'basis')
        need(len(set(b['mult']))==len(b['mult'])<=2,'multiplier')
        g={():Fr(1)}
        for c in b['mult']: g=mul(g,con[c])
        q={};it=iter(e)
        for i in range(n):
            for j in range(i,n):
                v=next(it)
                if v:
                    v=v.numerator*(den//v.denominator)*(1 if i==j else 2)
                    for m1,c1 in bas[i]:
                        for m2,c2 in bas[j]:
                            kk=m1+m2;q[kk]=q.get(kk,0)+v*c1*c2
        s={}
        for m,c in q.items(): m=tuple(sorted(m));s[m]=s.get(m,0)+c
        for n2,d in g.items():
            need(d.denominator==1,'integer');d=d.numerator
            for m,c in s.items(): kk=can(tuple(sorted(m+n2)));tot[kk]=tot.get(kk,0)+c*d
    want={}
    for m,c in f.items(): kk=can(m);want[kk]=want.get(kk,0)+c
    for kk in set(tot)|set(want): need(Fr(tot.get(kk,0),den)==want.get(kk,0),('identity',name,kk))
    print('   %-7s bound >= %s%s   degree %d, %d blocks (max %d), %.0fs'%(name,C,' + c(|x-x0|^2-r^2)' if name=='F0' else '',max(map(len,f)),len(E),big,time.time()-t0),flush=True)
# ------------------------------------------------------------------ 5. the K5 point
def pd(M):
    """exact positive definiteness by elimination"""
    M=[r[:] for r in M];n=len(M)
    for i in range(n):
        if M[i][i]<=0: return False
        for j in range(i+1,n):
            q=M[j][i]/M[i][i]
            for l in range(i,n): M[j][l]-=q*M[i][l]
    return True
def dif(p,t):
    r={}
    for m,c in p.items():
        k=m.count(t)
        if k: l=list(m);l.remove(t);l=tuple(l);r[l]=r.get(l,0)+c*k
    return r
def step_local():
    f,con=build('F0');X=FAMS[0];x0={t:(Q0 if t&16 else P0) for t in X}
    def ev(p,x=x0):
        s=Fr(0)
        for m,c in p.items():
            for v in m: c=c*x[v]
            s+=c
        return s
    need(max(map(len,f))==4,'degree');R=range(10)
    d1=[dif(f,t) for t in X];d2=[[dif(p,t) for t in X] for p in d1];d3=[[[dif(p,t) for t in X] for p in r] for r in d2]
    H=[[ev(p) for p in r] for r in d2]
    T3=[[ev(d3[i][j][l]) for j in R for l in R] for i in R]
    F4=sum(ev(dif(d3[i][j][l],t))**2 for i in R for j in R for l in R for t in X)      # Frobenius^2 of the 4th derivative
    lam,tau,r,om=Fr(284,1000),Fr(976,100),Fr(24,1000),Fr(832,10)
    need(r*r==Br2,'r')
    need(pd([[H[i][j]-(lam if i==j else 0) for j in R] for i in R]),'Hessian at x0')
    need(pd([[(tau*tau if i==j else 0)-sum(a*b for a,b in zip(T3[i],T3[j])) for j in R] for i in R]),'third derivative')
    need(F4<=om*om,'fourth derivative')
    mu=lam-tau*r-om*r*r/2;need(mu>0,'convexity')       # Hessian >= mu on the ball |x-x0| <= r
    need(ev(f)<BC,'f(x0) < C\'')
    for t in SING[:5]: need(ev(con[NM(t)])**2>4*Br2 and ev(con[NM(t)])>0,'ball in polytope')
    need(min(P0,Q0)>r,'ball in polytope')
    # phi(p,q)
    phi={}
    for m,c in f.items():
        b=sum(1 for v in m if v&16);k=(len(m)-b,b);phi[k]=phi.get(k,0)+c
    phi=clean(phi)
    need(phi=={(0,0):1,(1,0):-6,(1,1):-12,(1,2):24,(1,3):-12,(2,0):33,(2,1):36,(2,2):-36,(3,0):-86,(3,1):-12,(4,0):81},'phi')
    # numerical bracket: Newton in (p,q) with rational rounding, then f >= f(y) - |grad f(y)|^2/(2 mu) on the ball
    e2=lambda P,p,q:sum(c*p**a*q**b for (a,b),c in P.items())
    D=lambda P,i:{((a-1,b) if i==0 else (a,b-1)):c*(a,b)[i] for (a,b),c in P.items() if (a,b)[i]}
    p,q=P0,Q0;pp,pq=D(phi,0),D(phi,1);a,b,c=D(pp,0),D(pp,1),D(pq,1)
    for _ in range(5):
        A,B,E,u,v=(e2(z,p,q) for z in (a,b,c,pp,pq));d=A*E-B*B
        p,q=(Fr(round(z*10**40),10**40) for z in (p-(E*u-B*v)/d,q-(A*v-B*u)/d))
    y={t:(q if t&16 else p) for t in X};need(sum((y[t]-x0[t])**2 for t in X)<Br2,'y in ball')
    hi=ev(f,y);need(hi==e2(phi,p,q),'phi = f');g2=sum(ev(z,y)**2 for z in d1);lo=hi-g2/(2*mu);need(lo<=hi<BC and hi<C0,'order')
    need(g2<Fr(1,10**30)*mu*mu and sum((y[t]-x0[t])**2 for t in X)<Br2/4,'minimiser interior')   # |x*-y| <= |grad|/mu
    dec=lambda z,n:'0.%0*d'%(n,z*10**n//1)
    need(dec(lo,30)==dec(hi,30),'bracket')
    print('5. F0: Hessian >= %.4f on the ball r=%.3f; unique minimiser p=%s q=%s\n   e4 = %s...'%(mu,r,dec(p,20),dec(q,20),dec(hi,30)),flush=True)
    return hi
# ------------------------------------------------------------------ 6. construction
def step_construction(e4):
    """edges: all hitting 4-patterns of F0, the 4-patterns covering 1..5 inside stars (Q minus colour type 6), and 1234"""
    T,H,M=HIT[0];E={frozenset(Q) for Q in H};extra=set()
    for Q in M:
        extra.add(frozenset(Q)-{32} if len(Q)==5 else frozenset(SING[:4]))
    need(all(len(P)==4 for P in extra) and not (extra&E),'edges')
    need(all(any(P<=set(Q) for P in extra) for Q in M),'cover')
    # number of edges / b^4 = H + sum_{stars} N_{Q-6} + s1 s2 s3 s4 = f (s_6 = 1); distinct Q give distinct Q-6
    need(len(extra)==len(M),'count')
    f,_=build('F0');v=625*sum(c*Fr(1,5)**len(m) for m,c in f.items())           # b=5, one colour per pair and per singleton
    need(v==291 and 625*(e4-Fr(1,10**20))>290,'b=5')
    print('6. construction: %d + %d edge patterns meet every minimal hitting set; |E| = b^4 f(n/b); b=5: 291 = m_4(6,5)'%(len(E),len(extra)),flush=True)
def main():
    t0=time.time();step_families()
    for k in range(7): HIT[k]=hitting(k)
    print('2. minimal 5/6-hitting patterns per family:',[len(HIT[k][2]) for k in range(7)],flush=True)
    step_cover();print('3. pieces cover; dual load conditions checked:',{n:step_dual(n) for n in PIECE},flush=True)
    print('4. sum-of-squares certificates')
    for n in PIECE: sos(n)
    e4=step_local();step_construction(e4)
    print('ALL OK (%.0fs): m_4(6,b) >= e4*b^4 for every b >= 1, and m_4(6,b) = e4*b^4 + O(b^2)'%(time.time()-t0))
if __name__=='__main__': main()
