"""Exact verifier for: every weighted jam with 6 members has Q >= 3/7.   python3 verify6.py cert6.json
Self-contained, standard library only, integers and Fractions only.  See six-lists.md, Sections 4 and 5.
A monomial is (types, adj, pts): types = up to 3 bitmasks (vertices of the minimiser), adj = {(a,b):0/1} for a<b, pts = up to 2 indices of lambda."""
import sys, json, itertools
from fractions import Fraction as Fr
from math import lcm
if not __debug__: sys.exit('run without -O: the checks are assertions')
N=6; FULL=63
TYPES=[t for t in range(1,FULL) if bin(t).count('1')<=N-2]
F={2:Fr(1),3:Fr(3,4),4:Fr(1,2),5:Fr(27,64)}          # lower bounds for f(2..5)
assert 5**27 <= 2**64                                # 1/log2(5) >= 27/64
members=lambda t:[i for i in range(N) if t>>i&1]
PERMS={k:list(itertools.permutations(range(k))) for k in range(4)}

def possible(ty,adj):
    k=len(ty)
    for a,b in itertools.combinations(range(k),2):
        e=adj[a,b]
        if ty[a]==ty[b]:                             # same type = same vertex: not adjacent, same neighbours
            if e: return False
            for c in range(k):
                if c!=a and c!=b and adj[min(a,c),max(a,c)]!=adj[min(b,c),max(b,c)]: return False
        elif not e and (ty[a]|ty[b]==FULL or ty[a]&ty[b]==0): return False     # (J), Lemma 6
    return not(k==3 and not any(adj.values()) and ty[0]|ty[1]|ty[2]==FULL)      # (J)

def key(ty,adj,pts=()):
    """name of the S_6-orbit of the monomial (and of the order of its factors)"""
    k=len(ty); best=None
    for p in PERMS[k]:
        cell=[sum((ty[p[a]]>>i&1)<<a for a in range(k)) for i in range(N)]
        cnt=tuple(cell.count(c) for c in range(1<<k))
        ad=tuple(adj[min(p[a],p[b]),max(p[a],p[b])] for a,b in itertools.combinations(range(k),2))
        pt=tuple(sorted(cell[i] for i in pts))
        r=(k,cnt,ad,pt,len(pts)==2 and pts[0]==pts[1])
        if best is None or r<best: best=r
    return best
_memo={}
def var(m):
    ty,adj,pts=m; h=(ty,tuple(sorted(adj.items())),tuple(sorted(pts)))
    if h not in _memo: _memo[h]=key(ty,adj,pts) if possible(ty,adj) else None
    return _memo[h]
def times_x(m,V):
    """m*x_V = sum over the adjacencies of V to the vertices of m"""
    ty,adj,pts=m; k=len(ty)
    for e in itertools.product((0,1),repeat=k):
        a=dict(adj); a.update({(j,k):e[j] for j in range(k)})
        if possible(ty+(V,),a): yield (ty+(V,),a,pts),e
def times_l(m,i): return (m[0],m[1],m[2]+(i,))
def mono(ty=(),e=(),pts=()):
    ty=tuple(ty); return (ty,dict(zip(itertools.combinations(range(len(ty)),2),e)),tuple(pts))

class Form(dict):
    def put(s,m,c):
        v=var(m)
        if v is not None: s[v]=s.get(v,Fr(0))+c

def row(kind,m,arg,th):
    """linear form L with: L = 0 (kinds mass, degree) or L >= 0 (other kinds) for the averaged minimiser"""
    f=Form(); ty=m[0]
    if kind=='mass':                                   # m*(w(S_i)-1) = 0
        for V in TYPES:
            if V>>arg&1:
                for q,_ in times_x(m,V): f.put(q,1)
        f.put(m,-1)
    elif kind=='degree':                               # m*(w(N(U))-lambda(U)) = 0, U = arg-th vertex of m
        for V in TYPES:
            for q,e in times_x(m,V):
                if e[arg]: f.put(q,1)
        for i in members(ty[arg]): f.put(times_l(m,i),-1)
    elif kind=='sum':                                  # m*(2 theta - sum lambda) >= 0
        f.put(m,2*th)
        for i in range(N): f.put(times_l(m,i),-1)
    elif kind=='common':                               # x_T x_U (lambda(T&U) - w(N(T)&N(U))) >= 0, T,U not adjacent
        assert len(ty)==2 and ty[0]!=ty[1] and m[1][0,1]==0
        for i in members(ty[0]&ty[1]): f.put(times_l(m,i),1)
        for V in TYPES:
            for q,e in times_x(m,V):
                if e==(1,1): f.put(q,-1)
    elif kind=='union':                                # x_T x_U (w(N(T)|N(U)) - c) >= 0, T,U not adjacent
        assert len(ty)==2 and ty[0]!=ty[1] and m[1][0,1]==0
        a=N-bin(ty[0]|ty[1]).count('1'); c=Fr(arg)
        assert a>=1 and 0<=c<=1 and (a==1 or F[a]*(1-c)**2>=th)
        for V in TYPES:
            for q,e in times_x(m,V):
                if any(e): f.put(q,1)
        f.put(m,-c)
    elif kind in('paint','paint3'):
        assert len(ty)==1; T=ty[0]; a=N-bin(T).count('1')
        out=[i for i in range(N) if not T>>i&1]
        for U in TYPES:
            for q,e in times_x(m,U):
                if e[0]: continue
                for V in TYPES:
                    for r,g in times_x(q,V):
                        if g[0]: continue
                        if g[1]: f.put(r,Fr(1,2))      # x_T Q(G-N[T])
                        if kind=='paint3':             # -(1/2) sum m_i m_j + (1/4) sum m_i^2
                            for i in out:
                                for j in out:
                                    if U>>i&1 and V>>j&1: f.put(r,Fr(1,4) if i==j else Fr(-1,4))
        if kind=='paint':                              # - f(a) x_T (1-lambda(T))^2
            f.put(m,-F[a])
            for i in members(T):
                f.put(times_l(m,i),2*F[a])
                for j in members(T): f.put(times_l(times_l(m,i),j),-F[a])
        else: assert a==3
    else: raise ValueError(kind)
    return f

def block(root):
    """index set of the vector v and the matrix of monomials of  root * v v^T.  root = ('one',), ('type',T), ('lambda',)"""
    if root[0]=='type':
        T=root[1]
        idx=[None]+[('l',i) for i in range(N)]+[(U,b) for U in TYPES for b in (0,1) if possible((T,U),{(0,1):b})]
        base=mono((T,))
    else:
        idx=[None]+([('l',i) for i in range(N)] if root[0]=='one' else [])+[(U,None) for U in TYPES]
        base=mono(pts=() if root[0]=='one' else (0,))
    r=len(base[0])
    def ent(a,b):
        ms=[base]
        for z in (a,b):
            if z is None: continue
            if z[0]=='l': ms=[times_l(m,z[1]) for m in ms]
            else: ms=[q for m in ms for q,e in times_x(m,z[0]) if r==0 or e[0]==z[1]]
        return [v for v in map(var,ms) if v is not None]
    return idx,ent

def ldl_positive(Z):
    """symmetric rational matrix: all pivots of Gaussian elimination positive (LDL^T with D>0)"""
    n=len(Z); A=[r[:] for r in Z]
    if any(A[i][j]!=A[j][i] for i in range(n) for j in range(i)): return False
    L=1
    for r in A:
        for x in r: L=lcm(L,x.denominator)
    A=[[int(x*L) for x in r] for r in A]; prev=1       # fraction-free: pivot k = det_k/det_(k-1) up to scale
    for k in range(n):
        p=A[k][k]
        if p<=0: return False
        for i in range(k+1,n):
            f=A[k][i]
            for j in range(i,n):
                num=A[i][j]*p-f*A[k][j]; assert num%prev==0; A[i][j]=num//prev
        prev=p
    return True

def total(C,th,log=print):
    """coefficients of  sum mult*row + sum <B^T Z B, M>.  Raises AssertionError if a sign or definiteness condition fails."""
    c={}; strict=Fr(0)
    for kind,ty,e,pts,arg,mu in C['rows']:
        assert all(type(t) is int and t in TYPES for t in ty) and len(e)==len(ty)*(len(ty)-1)//2,'index out of range'
        assert all(type(z) is int and z in (0,1) for z in e) and all(type(i) is int and 0<=i<N for i in pts),'index out of range'
        if kind=='mass': assert type(arg) is int and 0<=arg<N,'index out of range'
        if kind=='degree': assert type(arg) is int and 0<=arg<len(ty),'index out of range'
        mu=Fr(mu); m=mono(ty,e,pts); assert possible(m[0],m[1])
        if kind not in('mass','degree'): assert mu>=0,'negative multiplier'
        if kind=='sum' and not ty and not pts: strict+=mu
        for v,a in row(kind,m,arg,th).items(): c[v]=c.get(v,0)+a*mu
    assert strict>0,'no strict row'
    for b in C['blocks']:
        idx,ent=block(tuple(b['root'])); n=len(idx); B=b['B']; Z=[[Fr(x) for x in r] for r in b['Z']]; k=len(B)
        assert len(Z)==k and all(len(r)==k for r in Z) and all(len(r)==n and all(type(x) is int for x in r) for r in B)
        assert ldl_positive(Z),'Z not positive definite'
        L=1
        for r in Z:
            for x in r: L=lcm(L,x.denominator)
        W=[[int(x*L) for x in r] for r in Z]
        ZB=[[sum(W[i][l]*B[l][j] for l in range(k) if B[l][j]) for j in range(n)] for i in range(k)]
        acc={}
        for i in range(n):
            nz=[l for l in range(k) if B[l][i]]
            for j in range(i,n):
                g=sum(B[l][i]*ZB[l][j] for l in nz)*(1 if i==j else 2)
                if g:
                    for v in ent(idx[i],idx[j]): acc[v]=acc.get(v,0)+g
        for v,g in acc.items(): c[v]=c.get(v,0)+Fr(g,L)
        log('block',b['root'],'order',n,'Z of order',k,'positive definite')
    return c,strict

def verify(C,th=Fr(3,7),log=print):
    try: c,strict=total(C,th,log)
    except AssertionError as e: log('REJECTED:',e or 'condition of a row fails'); return False
    bad=[v for v in c if c[v]>0]
    log('orbits',len(c),' zero',sum(x==0 for x in c.values()),' positive',len(bad),' strict multiplier',float(strict))
    return not bad
if __name__=='__main__':
    C=json.load(open(sys.argv[1])); ok=verify(C,Fr(sys.argv[2]) if len(sys.argv)>2 else Fr(3,7))
    print('VERIFIED: Q >= 3/7 for N = 6' if ok else 'NOT VERIFIED')
