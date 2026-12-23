# All ways an off-axis z can be compatible with P={-a,-b,0,b,a} on the unit circle. Exact, Z[A,B], A=e^{ia}, B=e^{ib}.
import itertools, pickle, sys, collections
from flint import fmpz_mpoly_ctx, Ordering
ctx=fmpz_mpoly_ctx.get(['A','B'],Ordering.lex); A,B=ctx.gens(); one=ctx.from_dict({(0,0):1}); zero=one-one
E=[(-1,0),(0,-1),(0,0),(0,1),(1,0)]               # exponents of P_i
def lp(d):                                         # Laurent dict add
    return {k:v for k,v in d.items() if v}
def mk(*t):
    d=collections.Counter()
    for (e,c) in t: d[e]+=c
    return lp(d)
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def nrm(g): # gap up to sign -> canonical positive (a coefficient first)
    return max(g,(-g[0],-g[1]))
def gap(i,j): return nrm(sub(E[i],E[j]))
def systems(ident=None):
    """ident: map gap->gap value for special families (a=2b etc). returns minimal systems"""
    f=(lambda g:g) if ident is None else ident
    T=[t for t in itertools.combinations(range(5),3) if len({f(gap(i,j)) for i,j in itertools.combinations(t,2)})==3]
    out=[]
    for L in [None]+[p for p in itertools.combinations(range(5),2) if p not in((0,4),(1,3))]:
        if L is None: rest=T; cls=[(i,) for i in range(5)]
        else:
            rest=[t for t in T if not set(L)<=set(t)]; cls=[L]+[(i,) for i in range(5) if i not in L]
        opts=[]
        for c in cls:
            o={}
            for t in rest:
                if set(c)&set(t):
                    for i,j in itertools.combinations(t,2):
                        o.setdefault(f(gap(i,j)),set()).add(t)
            opts.append([(c,g,frozenset(s)) for g,s in o.items()])
        for ch in itertools.product(*[[None]+o for o in opts]):
            ch=[x for x in ch if x]
            cov=set().union(*[x[2] for x in ch]) if ch else set()
            if len(cov)<len(rest): continue
            if any(len(set().union(*[y[2] for y in ch if y is not x]))==len(rest) for x in ch): continue
            out.append((L,[(x[0][0],x[1]) for x in ch]))
    return T,out
def poly(d,sh):  # Laurent dict -> poly with shift
    return ctx.from_dict({(k[0]+sh[0],k[1]+sh[1]):v for k,v in d.items()})
def row(cond):
    # returns [cV,cw,cwbar,rhs] as polys
    if cond[0]=='L':
        _,i,j=cond; s=(E[i][0]+E[j][0],E[i][1]+E[j][1])   # wbar*q_iq_j - w = 0
        r=[{}, {(0,0):-1},{s:1},{}]
    else:
        _,i,g=cond; e=E[i]; n=(-e[0],-e[1]); m=(-g[0],-g[1])
        r=[{(0,0):1},{n:-1},{e:-1},mk((g,-1),(m,-1))]
    ks=[k for d in r for k in d]; sh=(-min(k[0] for k in ks),-min(k[1] for k in ks))
    return [poly(d,sh) for d in r]
def det3(M): 
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
def solve(R):
    M=[r[:3] for r in R]; b=[r[3] for r in R]; D=det3(M); s=[]
    for k in range(3):
        N=[list(m) for m in M]
        for t in range(3): N[t][k]=b[t]
        s.append(det3(N))
    return D,s     # V,w,wbar = s/D
def conds(sys_):
    L,ch=sys_; c=[]
    if L: c.append(('L',)+tuple(L))
    return c+[('C',i,g) for i,g in ch]
if __name__=='__main__':
    T,S=systems(); print('scalene',T,'systems',len(S))
    print(collections.Counter((s[0] is not None,len(s[1])) for s in S))
    gen=[]; curves=collections.defaultdict(list); pts=[]; memo={}
    mn=min(len(conds(s)) for s in S); print('min conditions',mn); assert mn>=3
    for s in S:
        c=conds(s); R=[row(x) for x in c]; D,(V,w,wb)=solve(R[:3]); assert not D.is_zero()
        f=w*wb-V*D-D*D                         # |w|^2-1=V
        ex=[r[0]*V+r[1]*w+r[2]*wb-r[3]*D for r in R[3:]]
        G=f
        for e in ex: G=G.gcd(e)
        z=(V,w,wb,D)
        if G.is_zero(): gen.append((s,z)); continue
        facs=[p for p,_ in G.factor()[1]]
        for p in facs: curves[p.repr() if 0 else str(p)].append((s,z))
        if ex: 
            q=[(x/G if not x.is_zero() else x) for x in [f]+ex]
            pts.append((s,z,q))
    print('generic names',len(gen),'curve factors',len(curves),'point systems',len(pts))
    pickle.dump(([ (s,[str(x) for x in z]) for s,z in gen],{k:[(s,[str(x) for x in z]) for s,z in v] for k,v in curves.items()},
       [(s,[str(x) for x in z],[str(x) for x in q]) for s,z,q in pts]),open('names.pkl','wb'))
    for k in sorted(curves,key=len)[:60]: print(len(curves[k]),k[:110])
