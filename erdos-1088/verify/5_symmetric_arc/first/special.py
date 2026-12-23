# a=m*b, m=2,3: points -m,-1,0,1,m times b, Q=e^{ib}. One parameter.
import itertools, collections, sys, math
from flint import fmpz_poly, acb, arb, ctx as fctx
fctx.prec=400
x=fmpz_poly([0,1])
def systems(X):
    T=[t for t in itertools.combinations(range(5),3) if len({abs(X[i]-X[j]) for i,j in itertools.combinations(t,2)})==3]
    lines=collections.defaultdict(list)
    for p in itertools.combinations(range(5),2): lines[X[p[0]]+X[p[1]]].append(p)
    del lines[0]                      # the axis
    out=[]
    for m,ps in [(None,[])]+sorted(lines.items()):
        rest=[t for t in T if not any(set(p)<=set(t) for p in ps)]
        cls=list(ps)+[(i,) for i in range(5) if not any(i in p for p in ps)]
        opts=[]
        for c in cls:
            o={}
            for t in rest:
                if set(c)&set(t):
                    for i,j in itertools.combinations(t,2): o.setdefault(abs(X[i]-X[j]),set()).add(t)
            opts.append([(c,g,frozenset(s)) for g,s in o.items()])
        for ch in itertools.product(*[[None]+o for o in opts]):
            ch=[y for y in ch if y]
            if len(set().union(*[y[2] for y in ch]))<len(rest): continue
            if any(len(set().union(*[y[2] for y in ch if y is not z]))==len(rest) for z in ch): continue
            out.append((m,tuple((X[y[0][0]],y[1]) for y in ch)))
    return T,out
def row(c):   # V,w,wbar | rhs ; Laurent in Q as (shifted) polys
    if c[0]=='L': r=[{}, {0:-1},{c[1]:1},{}]
    else: _,e,g=c; r=[{0:1},{-e:-1},{e:-1},{g:-1,-g:-1}]
    s=-min(k for d in r for k in d); o=[]
    for d in r: o.append(sum((v*x**(k+s) for k,v in d.items()),fmpz_poly([0])))
    return o
if __name__=='__main__':
    for m in (2,3):
        X=[-m,-1,0,1,m]; T,S=systems(X)
        print('m',m,'scalene',len(T),'systems',collections.Counter((s[0] is not None,len(s[1])) for s in S))
        for s in S:
            if (s[0] is not None)+len(s[1])<=2: print('  two-condition',s)
