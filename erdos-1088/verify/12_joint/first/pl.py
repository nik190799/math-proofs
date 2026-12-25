import itertools, collections, sys, pickle, time
from flint import fmpz_mpoly_ctx, Ordering
C=fmpz_mpoly_ctx.get(('A','B'),Ordering.lex); A,B_=C.gens(); one=C.constant(1); zero=C.constant(0)
P=[(0,0),(1,0),(-1,0),(0,1),(0,-1)]
def lau(terms): # list (coef,(i,j)) dict laurent
    d=collections.Counter()
    for c,e in terms: d[e]+=c
    return {e:c for e,c in d.items() if c}
def add(p,q,s=1): return (p[0]+s*q[0],p[1]+s*q[1])
neg=lambda p:(-p[0],-p[1])
def chord(i,j): m=add(P[i],P[j],-1); return lau([(2,(0,0)),(-1,m),(-1,neg(m))])
def row(r):
    es=[e for x in r for e in x]; mi=min(e[0] for e in es); mj=min(e[1] for e in es)
    out=[]
    for x in r: out.append(C.from_dict({(e[0]-mi,e[1]-mj):c for e,c in x.items()}) if x else zero)
    # sign normalise
    return tuple(out)
def bis(i,j): return row(({},{(0,0):1},lau([(-1,add(P[i],P[j]))]),{}))
def cir(i,r): return row(({(0,0):1},{neg(P[i]):-1},{P[i]:-1},{e:-c for e,c in r.items()}))
T=[]
for t in itertools.combinations(range(5),3):
    i,j,k=t; d=[chord(i,j),chord(j,k),chord(i,k)]
    if d[0]==d[1] or d[1]==d[2] or d[0]==d[2]: continue
    T.append([bis(i,j),bis(j,k),bis(i,k)]+[cir(x,r) for x in t for r in d])
print(len(T),'scalene')
def minor(rows,cols):
    m=[[r[c] for c in cols] for r in rows]
    if len(m)==2: return m[0][0]*m[1][1]-m[0][1]*m[1][0]
    return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
fc={}
def fac(p):
    k=str(p)
    if k not in fc: fc[k]=tuple(str(f) if True else 0 for f,e in p.factor()[1]); [PO.setdefault(str(f),f) for f,e in p.factor()[1]]
    return fc[k]
PO={}
leaves={}; F=collections.Counter(); DEN=collections.Counter(); gen=[]; two=0; W=set(); incons=0
def dfs(rows,Ti):
    global two,incons
    k=len(rows)
    if sum(r[0]==0 for r in rows)>1: return  # two bisectors: z=O
    if k==3:
        key=frozenset(str(tuple(map(str,r))) for r in rows)
        if key in leaves: return
        D=minor(rows,(0,1,2)); 
        if D==0: incons+=1; leaves[key]=None; return
        D1=minor([(-r[3],r[1],r[2]) for r in rows],(0,1,2));D2=minor([(r[0],-r[3],r[2]) for r in rows],(0,1,2));D3=minor([(r[0],r[1],-r[3]) for r in rows],(0,1,2))
        for f in fac(D): DEN[f]+=1
        Q=D2*D3-(D1-D)*D
        fs=() if Q==0 else fac(Q)
        leaves[key]=(D,D1,D2,D3,fs,Q==0)
        if Q!=0:
            for f in fs: F[f]+=1
        return
    while Ti<len(T):
        dep=False
        for c in T[Ti]:
            if c in rows: dep=True;break
            if all(minor(rows+[c],cc)==0 for cc in itertools.combinations(range(4),k+1)): dep=True;break
        if not dep: break
        Ti+=1
    if Ti==len(T): two+=1; print('two-condition',rows); return
    for c in T[Ti]: dfs(rows+[c],Ti+1)
t0=time.time()
for c in T[0]: dfs([c],1)
print('leaves',len(leaves),'inconsistent',incons,'identically Q=0',sum(1 for v in leaves.values() if v and v[5]),'two',two,time.time()-t0)
print('curve factors',len(F),'denominator factors',len(DEN))
print(list(DEN)); 
pickle.dump((sorted(F),sorted(DEN)),open('plF.pkl','wb'))
dg=collections.Counter((PO[f].degrees()) for f in F); print(dg)
import cmath, math, random
# names mod f, and residual pairs
SPEC={'A','B','A - 1','B - 1','A + 1','B + 1','A - B','A*B - 1','A^2 - B','A - B^2','A*B^2 - 1','A^2*B - 1','A + B','A*B + 1','A^2 + A + 1','B^2 + B + 1','A - B^3','A*B^3 - 1','A^3*B - 1','A^3 - B'}
pairs=set(); nm=collections.defaultdict(set); t0=time.time()
def div(g,f):
    return divmod(g,f)[1]==0
fl=0
for key,v in leaves.items():
    if v is None: continue
    D,D1,D2,D3,fs,idz=v
    unres=None
    for t in T:
        rs=[r[0]*D1+r[1]*D2+r[2]*D3+r[3]*D for r in t]
        if any(x==0 for x in rs): continue
        # process f's still alive
        pass
    for f in (fs if not idz else ()):
        if f in SPEC: continue
        ff=PO[f]; ok=True
        for t in T:
            rs=[r[0]*D1+r[1]*D2+r[2]*D3+r[3]*D for r in t]
            if any(x==0 for x in rs): continue
            gs=[]; served=False
            for x in rs:
                g=fac(x)
                if f in g: served=True; break
                gs.append(g)
            if served: continue
            ok=False
            for g in gs:
                for h in g:
                    if h not in SPEC: pairs.add((f,h))
            break
        if ok: nm[f].add(key)
    if idz:
        # generic existing: must serve all or give curves
        for t in T:
            rs=[r[0]*D1+r[1]*D2+r[2]*D3+r[3]*D for r in t]
            if any(x==0 for x in rs): continue
            fl+=1; print('idz leaf not serving; new curves', {h for x in rs for h in fac(x)}-SPEC); break
pairs={tuple(sorted(p)) for p in pairs}
print('named curves',len(nm),'residual pairs',len(pairs),'all factors',len(PO),time.time()-t0)
cp=set(itertools.combinations(sorted(nm),2)); print('named curve pairs',len(cp),'union',len(cp|pairs))
pickle.dump((sorted(nm),sorted(pairs),sorted(cp)),open('plP.pkl','wb'))
