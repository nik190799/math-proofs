"""Exact verifier for: every weighted jam with 7 members has Q >= 19/50.   python3 verify7.py cert7.json [theta]
Kinds of rows as in seven-lists.md, Sections 3 and 4.  Self-contained, standard library only, integers and Fractions only.
A monomial is (types, adj, pts): types = up to 3 bitmasks (vertices of the minimiser), adj = {(a,b):0/1} for a<b, pts = up to 2 indices of lambda."""
import sys, json, itertools
from fractions import Fraction as Fr
from math import lcm
if not __debug__: sys.exit('run without -O: the checks are assertions')
F={2:Fr(1),3:Fr(3,4),4:Fr(1,2),5:Fr(1,2),6:Fr(3,7)}  # f(2..6): six-lists.md (Lemma 5, Theorem 1) and five-lists.md
def setup(n):
    global N,FULL,TYPES
    N=n; FULL=(1<<n)-1; TYPES=[t for t in range(1,FULL) if bin(t).count('1')<=N-2]; _memo.clear(); _kmemo.clear()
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
    """name of the S_7-orbit of the monomial (and of the order of its factors)"""
    k=len(ty); best=None; assert k<=3 and len(pts)<=2,'monomial too large'
    for p in PERMS[k]:
        cell=[sum((ty[p[a]]>>i&1)<<a for a in range(k)) for i in range(N)]
        cnt=tuple(cell.count(c) for c in range(1<<k))
        ad=tuple(adj[min(p[a],p[b]),max(p[a],p[b])] for a,b in itertools.combinations(range(k),2))
        pt=tuple(sorted(cell[i] for i in pts))
        r=(k,cnt,ad,pt,len(pts)==2 and pts[0]==pts[1])
        if best is None or r<best: best=r
    return best
_memo={}; _kmemo={}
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

# --- virtual jam (Lemma 2 of seven-lists.md): T = {1..N-4}; index 0 = the constant 1, A = weight y_A (A=1..14), 14+A = z_A (A=1..15), A = set of the 4 members outside T
HEAVY=((1,0,3,2),(1,0,3,0),(1,0,0,0),(1,0,0,1))      # HEAVY[g][i] = j: y_{ij} is the heaviest pair at i; y_{01} the heaviest of all
VN=30; S4=list(itertools.permutations(range(4)))
vset=lambda x:x if x<=14 else x-14
def vact(x,p): return 0 if x==0 else sum(1<<p[i] for i in range(4) if vset(x)>>i&1)+(14 if x>14 else 0)
vv=lambda g,x,y:('virtual',g,min(x,y),max(x,y))
def vrow(kind,arg):
    f=Form(); r=N-4; T=(1<<r)-1; mT=mono((T,))
    def inc(v,c): f[v]=f.get(v,Fr(0))+c
    if kind=='vsplit':                                 # sum_g sum_orbit M_g[x,y] = |orbit| * average of x_T*(1 or z_A)*(1 or z_B)
        x,y=arg; assert all(q==0 or 15<=q<=29 for q in arg)
        orb={tuple(sorted((vact(x,p),vact(y,p)))) for p in S4}
        for g in range(4):
            for u,v in orb: inc(vv(g,u,v),1)
        ms=[mT]
        for q in (x,y):
            if q: ms=[n for m in ms for U in TYPES if U>>r==q-14 for n,e in times_x(m,U) if e[0]]
        for n in ms: f.put(n,-len(orb))
    elif kind=='vmass':                                # M_g[ sum_{A ni i}(y_A+z_A) - 1 , b] = 0
        g,i,b=arg; assert g in range(4) and i in range(4) and b in range(VN)
        for x in range(1,VN):
            if vset(x)>>i&1: inc(vv(g,x,b),1)
        inc(vv(g,0,b),-1)
    elif kind=='vord':                                 # M_g[y_big - y_small, b] >= 0
        g,B,S,b=arg; assert g in range(4) and b in range(VN) and bin(S).count('1')==2 and 1<=S<=12
        ok=B==3 or any(B==(1<<i|1<<HEAVY[g][i]) and S>>i&1 for i in range(4)); assert ok and B!=S
        inc(vv(g,B,b),1); inc(vv(g,S,b),-1)
    elif kind=='vedge':                                # x_T Q(G-N[T]) - sum_g (edges of the virtual jam) >= 0
        for U in TYPES:
            for q,e in times_x(mT,U):
                if e[0]: continue
                for V in TYPES:
                    for n,h in times_x(q,V):
                        if not h[0] and h[1]: f.put(n,Fr(1,2))
        for g in range(4):
            E=[(A,B) for A in range(1,15) for B in range(A+1,15) if A&B==0 or A|B==15]
            for i in range(4):
                E.append(tuple(1<<i|1<<j for j in range(4) if j!=i and j!=HEAVY[g][i]))
            for A,B in E: inc(vv(g,A,B),-1)
    else: raise ValueError(kind)
    return f

def row(kind,m,arg,th):
    if kind[0]=='v': return vrow(kind,arg)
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
    if root[0]=='virtual': return list(range(VN)),lambda a,b:[vv(root[1],a,b)]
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
    """symmetric integer matrix: all pivots of Gaussian elimination positive (LDL^T with D>0)"""
    n=len(Z); A=[r[:] for r in Z]
    if any(A[i][j]!=A[j][i] for i in range(n) for j in range(i)): return False
    prev=1       # fraction-free: pivot k = det_k/det_(k-1) up to scale
    for k in range(n):
        p=A[k][k]
        if p<=0: return False
        for i in range(k+1,n):
            f=A[k][i]
            for j in range(i,n):
                num=A[i][j]*p-f*A[k][j]; assert num%prev==0; A[i][j]=num//prev
        prev=p
    return True

EQ=('mass','degree','vsplit','vmass')
def total(C,th,log=print):
    """coefficients of  sum mult*row + sum <Z, M>.  Raises AssertionError if a sign or definiteness condition fails."""
    c={}; strict=Fr(0); assert 2*th<1                  # Lemma 8: no type of size N-1, lambda(T)<1
    for kind,ty,e,pts,arg,mu in C['rows']:
        assert all(type(t) is int and t in TYPES for t in ty) and len(e)==len(ty)*(len(ty)-1)//2,'index out of range'
        assert all(type(z) is int and z in (0,1) for z in e) and all(type(i) is int and 0<=i<N for i in pts),'index out of range'
        if kind=='mass': assert type(arg) is int and 0<=arg<N,'index out of range'
        if kind=='degree': assert type(arg) is int and 0<=arg<len(ty),'index out of range'
        mu=Fr(mu); m=mono(ty,e,pts); assert possible(m[0],m[1])
        if kind not in EQ: assert mu>=0,'negative multiplier'
        if kind=='sum' and not ty and not pts: strict+=mu
        for v,a in row(kind,m,arg,th).items(): c[v]=c.get(v,0)+a*mu
    assert strict>0,'no strict row'
    for b in C['blocks']:
        r=b['root']; assert r in(['one'],['lambda']) or len(r)==2 and type(r[1]) is int and (r[0]=='type' and r[1] in TYPES or r[0]=='virtual' and r[1] in range(4)),'bad root'
        idx,ent=block(tuple(b['root'])); n=len(idx); L=b['den']; low=b['Z']     # Z = (lower triangle low)/den, integers
        assert type(L) is int and L>0 and len(low)==n and all(len(r)==i+1 and all(type(x) is int for x in r) for i,r in enumerate(low))
        W=[[low[max(i,j)][min(i,j)] for j in range(n)] for i in range(n)]
        assert ldl_positive(W),'Z not positive definite'
        acc={}
        for i in range(n):
            for j in range(i,n):
                g=W[i][j]*(1 if i==j else 2)
                if g:
                    for v in ent(idx[i],idx[j]): acc[v]=acc.get(v,0)+g
        for v,g in acc.items(): c[v]=c.get(v,0)+Fr(g,L)
        log('block',b['root'],'order',n,'Z positive definite')
    return c,strict

def verify(C,th,log=print):
    try: c,strict=total(C,th,log)
    except (AssertionError,ArithmeticError,ValueError,IndexError,TypeError,KeyError) as e: log('REJECTED:',e or 'condition of a row fails'); return False
    bad=[v for v in c if c[v]>0]
    log('orbits',len(c),' zero',sum(x==0 for x in c.values()),' positive',len(bad),' strict multiplier',float(strict))
    return not bad
if __name__=='__main__':
    C=json.load(open(sys.argv[1])); assert C['N']==7; setup(7); th=Fr(sys.argv[2] if len(sys.argv)>2 else C['theta']); ok=verify(C,th)
    print(f'VERIFIED: Q >= {th} for N = {N}' if ok else 'NOT VERIFIED')
