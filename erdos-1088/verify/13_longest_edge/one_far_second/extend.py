# Refute a full pattern on points 0..m-1 (d: pair->colour) by extending a rigid 4- or 5-subset point by point,
# ball arithmetic (300 bits). Sound: a branch is dropped only on a certified violation.
import itertools as it
from flint import arb
import patterns as alg
def sq(x): return x*x
class Unknown(Exception): pass
def coords(D,n):
    """D[i][j] squared distances (balls). returns list of coords or None"""
    if not D[0][1]>0: return None
    # choose order so that points 0,1,2 are not collinear
    r=D[0][1].sqrt(); X=[(arb(0),arb(0)),(r,arb(0))]; base=None
    xs={i:(D[0][1]+D[0][i]-D[1][i])/(2*r) for i in range(2,n)}
    for i in range(2,n):
        if D[0][i]-sq(xs[i])>0: base=i; break
    if base is None: return None
    yb=(D[0][base]-sq(xs[base])).sqrt(); out=X[:]
    for i in range(2,n):
        if i==base: out.append((xs[i],yb))
        else: out.append((xs[i],((D[0][i]+D[0][base]-D[i][base])/2-xs[i]*xs[base])/yb))
    return out
def dist(p,q): return sq(p[0]-q[0])+sq(p[1]-q[1])
def check(pos,d,val,zc,w,p):
    """add point w at p; returns new val dict or None if certified impossible"""
    v=dict(val)
    for a,q in pos.items():
        c=d[min(a,w),max(a,w)]; x=dist(p,q)
        if c in v:
            if not v[c].overlaps(x): return None
            if x.rad()<v[c].rad(): v[c]=x
        else: v[c]=x
    for c in v:
        for e in v:
            if c in zc and e not in zc and v[c]<v[e]: return None
    return v
def conds(pos,d,val,w):
    L=[]; by={}
    for a,q in pos.items():
        c=d[min(a,w),max(a,w)]; k=sq(q[0])+sq(q[1])
        if c in val: L.append((arb(1),-2*q[0],-2*q[1],val[c]-k))      # s-2a.x = r^2-|a|^2
        by.setdefault(c,[]).append((q,k))
    for c,l in by.items():
        if c in val: continue
        (q,k)=l[0]
        for (r,j) in l[1:]: L.append((arb(0),2*(r[0]-q[0]),2*(r[1]-q[1]),j-k))   # |x-q|^2=|x-r|^2
    return L
def places(pos,d,val,w):
    """superset of positions of w, or None if undetermined"""
    L=conds(pos,d,val,w); 
    if len(L)<2: return None
    # three independent linear conditions
    best=None
    for A,B,C in it.islice(it.combinations(L,3),40):
        D=alg.det3([A[:3],B[:3],C[:3]])
        if D.contains(0): continue
        g=lambda k:alg.det3([[R[3] if j==k else R[j] for j in range(3)] for R in (A,B,C)])/D
        return [(g(1),g(2))]
    for A,B in it.combinations(L,2):
        # eliminate s: a line; plus one circle (or two lines)
        if A[0].is_zero() and B[0].is_zero():
            D=A[1]*B[2]-A[2]*B[1]
            if D.contains(0): continue
            return [((A[3]*B[2]-A[2]*B[3])/D,(A[1]*B[3]-A[3]*B[1])/D)]
        if A[0].is_zero(): A,B=B,A       # A is a circle
        l=(B[1]-A[1],B[2]-A[2],B[3]-A[3]) if not B[0].is_zero() else B[1:]
        n2=sq(l[0])+sq(l[1])
        if n2.contains(0): continue
        # point on line nearest origin + t*(dir), circle x^2+y^2+A1x+A2y=A3
        x0,y0=l[0]*l[2]/n2,l[1]*l[2]/n2; ux,uy=-l[1],l[0]
        a=n2; b=2*(x0*ux+y0*uy)+A[1]*ux+A[2]*uy; c=sq(x0)+sq(y0)+A[1]*x0+A[2]*y0-A[3]
        di=b*b-4*a*c
        if di<0: return []
        if di.contains(0):
            h=di.abs_upper().sqrt(); r=[arb(0,h)]
        else: r=[di.sqrt(),-di.sqrt()]
        return [(x0+(-b+s)/(2*a)*ux,y0+(-b+s)/(2*a)*uy) for s in r]
    return None
def dfs(pos,d,val,zc,m,used):
    rest=[w for w in range(m) if w not in pos]
    if not rest: raise Unknown('full')      # all points placed without a certified violation: not refuted
    best=None
    for w in rest:
        P=places(pos,d,val,w)
        if P is None: continue
        K=[]
        for p in P:
            v=check(pos,d,val,zc,w,p)
            if v is not None: K.append((p,v))
        if best is None or len(K)<len(best[1]): best=(w,K)
        if not K: break
    if best is None: raise Unknown('loose')
    w,K=best; used.add(w)
    for p,v in K:
        q=dict(pos); q[w]=p; dfs(q,d,v,zc,m,used)
def refute_full(d,m,z,getsurv):
    """z = index of far point or None. returns set of used points if refuted, else None"""
    seeds=[]
    for k in(4,5):
        for Q in it.combinations(range(m),k):
            cc=[d[e] for e in it.combinations(Q,2)]; col=alg.relabel(cc)
            if max(col)+1>(2 if k==4 else 4): continue
            big=z is not None and Q[-1]==z
            s=getsurv(col,k,big)
            if s is None: continue
            seeds.append((len(s[1]),k,Q,s))
    seeds.sort(key=lambda t:t[:3]); best=None; why='noseed'
    zc={d[e] for e in d if z in e}
    for n,k,Q,(c,S) in seeds:
        cc=[d[e] for e in it.combinations(Q,2)]; col=alg.relabel(cc)
        # permutation taking canonical form to Q
        for f,ix in alg.perms(k,z is not None and Q[-1]==z):
            if alg.relabel([col[i] for i in ix])==c: break
        QQ=[Q[a] for a in f]; used=set(Q)
        try:
            for v in S:
                D=[[arb(0)]*k for _ in range(k)]
                for (a,b),x in zip(it.combinations(range(k),2),c): D[a][b]=D[b][a]=v[x]
                X=coords(D,k)
                if X is None:
                    for g in it.permutations(range(k)):
                        X=coords([[D[g[a]][g[b]] for b in range(k)] for a in range(k)],k)
                        if X: X=[X[g.index(a)] for a in range(k)]; break
                    if X is None: raise Unknown('collinear')
                pos=dict(zip(QQ,X)); val={}
                for (a,b),x in zip(it.combinations(range(k),2),c): val[d[min(QQ[a],QQ[b]),max(QQ[a],QQ[b])]]=v[x]
                dfs(pos,d,val,zc,m,used)
        except Unknown as e: why=str(e); continue
        if best is None or len(used)<len(best): best=used
        if len(best)<=6: break
    return best,why
