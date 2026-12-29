# the real shapes of a rigid pattern as input lines for grow.cpp
# line: pattern  x0 y0 x1 y1 ... (45 digits)  radius  L  D ; L: one letter per pair, equal letters <=> the bisectors are the same line; D: equal letters <=> parallel bisectors (both decided exactly)
from core import *
EDGES={n:[(i,j) for j in range(1,n) for i in range(j)] for n in (6,7)}
def realp(q,c,tol=1e-37):
    old=flint.ctx.prec
    try:
        flint.ctx.prec=256; z=q.numer()
        while 1:
            rr=[t for t,_ in z.complex_roots() if t.imag==0] if z.degree()>1 else [flint.acb(flint.arb(-z[0])/flint.arb(z[1]))]
            S=[[evalp(x,t.real) for x in c] for t in rr]
            if all(float(x.rad())<tol for s in S for x in s): return S
            flint.ctx.prec*=2
            if flint.ctx.prec>40000: raise SErr('precision')
    finally: flint.ctx.prec=old
import re
def poly(s):
    s=s.replace(' ','').replace('(','').replace(')','').replace('-','+-'); co={}
    for t in s.split('+'):
        if not t: continue
        m=re.fullmatch(r'(-?)(\d+(?:/\d+)?)?\*?(x(?:\^(\d+))?)?',t); assert m,t
        k=0 if not m[3] else int(m[4] or 1); u=(m[2] or '1').split('/'); v=fmpq(int(u[0]),int(u[1]) if len(u)>1 else 1)
        co[k]=co.get(k,fmpq(0))+(-v if m[1] else v)
    return fmpq_poly([co.get(i,fmpq(0)) for i in range(max(co)+1)] if co else [])
def classes(X,q,Y,EDG):
    # X: points as polynomials mod q, Y: the same as balls. exact classes of the bisectors of all pairs
    N=[];C=[]
    for i,j in EDG:
        a,b=X[i],X[j]; N.append((b[0]-a[0],b[1]-a[1])); C.append((b[0]*b[0]+b[1]*b[1]-a[0]*a[0]-a[1]*a[1])%q)
    n1=[];c1=[]
    for i,j in EDG:
        a,b=Y[i],Y[j]; n1.append((b[0]-a[0],b[1]-a[1])); c1.append(b[0]*b[0]+b[1]*b[1]-a[0]*a[0]-a[1]*a[1])
    D=[];L=[];rd=[];rl=[]
    for e in range(len(EDG)):
        n=N[e];h=None
        for k,f in enumerate(rd):
            m=N[f]
            if (n1[e][0]*n1[f][1]-n1[e][1]*n1[f][0]).contains(0) and (n[0]*m[1]-n[1]*m[0])%q==0: h=k;break
        if h is None: h=len(rd);rd.append(e)
        D.append(h);g=None
        for k,f in enumerate(rl):
            if D[f]==h and (c1[e]*n1[f][0]-c1[f]*n1[e][0]).contains(0) and (c1[e]*n1[f][1]-c1[f]*n1[e][1]).contains(0) and (C[e]*N[f][0]-C[f]*n[0])%q==0 and (C[e]*N[f][1]-C[f]*n[1])%q==0: g=k;break
        if g is None: g=len(rl);rl.append(e)
        L.append(g)
    f=lambda v:''.join('abcdefghijklmnopqrstu'[x] for x in v)
    return f(L),f(D)
def shapes(r):
    N={15:6,21:7}[len(r['p'])]; EDG=EDGES[N]
    out=[]
    for g in r['F']:
        if g['x'] or not g['r']: continue
        q=poly(g['q']);c=[poly(s) for s in g['c']]; S=realp(q,c); assert len(S)==g['r']
        v=iter(c);X=[None]*N;X[r['b'][0]]=(poly('0'),)*2;X[r['b'][1]]=(poly('1'),poly('0'))
        for i in range(N):
            if X[i] is None:X[i]=(next(v),next(v))
        # equations and 'different colours differ' tested again, exactly
        cl={}
        for e,(i,j) in enumerate(EDG):
            u=X[i][0]-X[j][0];w=X[i][1]-X[j][1];d=(u*u+w*w)%q;k=r['p'][e];assert cl.setdefault(k,d)==d
        V=list(cl.values());assert all(d!=0 for d in V) and all(V[a]!=V[b] for a in range(len(V)) for b in range(a))
        v=iter(S[0]);Y=[None]*N;A=flint.arb;Y[r['b'][0]]=(A(0),A(0));Y[r['b'][1]]=(A(1),A(0))
        for i in range(N):
            if Y[i] is None:Y[i]=(next(v),next(v))
        L=classes(X,q,Y,EDG)
        for s in S: out.append((s,L))
    kept=[];used=set()
    ov=lambda a,b:all((x-y if k%2==0 else x+y).contains(0) for k,(x,y) in enumerate(zip(a,b)))
    for a,(s,L) in enumerate(out):
        if a in used: continue
        m=[b for b in range(len(out)) if ov(s,out[b][0])]   # listed solutions that can be the mirror image of s
        if len(m)==1: used.add(m[0])
        kept.append((s,L))
    return kept,r['b']
def lines(r):
    K,bb=shapes(r); assert K; N={15:6,21:7}[len(r['p'])]; out=[]
    for s,L in K:
        v=iter(s);P=[None]*N;P[bb[0]]=(0,0);P[bb[1]]=(1,0)
        for i in range(N):
            if P[i] is None:P[i]=(next(v),next(v))
        z=[]
        for a in P:
            for x in a:
                t=str(x) if isinstance(x,int) else x.mid().str(45,radius=False)
                if not isinstance(x,int) and not x.is_exact() and float(t) in (0.0,1.0) and abs(float(x.mid()-round(float(t))))<1e-30: raise SystemExit('inexact 0 or 1 in '+r['p'])   # grow.cpp takes 0 and 1 as exact
                z.append(t)
        out.append(r['p']+' '+' '.join(z)+' 1e-36 '+L[0]+' '+L[1]+'\n')
    return out
