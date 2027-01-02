# Two concentric regular k-gons {w^i}, {z w^j} (w=exp(2 pi i/k)), plus one ring.  Lists ALL z for which the union can be 5-free.
# Every distance^2 is LINEAR in (1,u,x,y), u=x^2+y^2:  m_d=u+1-2Re(z w^d) (d=j-i), A_a=2-2cos, B_b=u(2-2cos).
# Ball arithmetic (600 digits) + norm bound for zero tests (all tested numbers are algebraic integers of degree <=20, conjugates<1e16).
# usage: two.py k [n=5]   exit 1 if the result is not the one stated in Section 4 of symmetric.md
import sys, itertools, numpy as np
from flint import arb, ctx
ctx.dps=600
k=int(sys.argv[1]); n=int(sys.argv[2]) if len(sys.argv)>2 else 5
h=k//2; pi=arb.pi()
C=[2*(2*pi*d/k).cos() for d in range(k)]; Sn=[2*(2*pi*d/k).sin() for d in range(k)]
TH=arb(10)**-400
def iszero(v):
    if v.contains(0):
        assert abs(v)<TH; return True
    assert abs(v)>TH; return False
def sgn(v): return 0 if iszero(v) else (1 if v>0 else -1)
# symbols 0..k-1: m_d ; k-1+a: A_a ; k-1+h+b: B_b   (coeffs of 1,u,x,y)
sym=[(arb(1),arb(1),-C[d],Sn[d]) for d in range(k)]+[(2-C[a],arb(0),arb(0),arb(0)) for a in range(1,h+1)]+[(arb(0),2-C[a],arb(0),arb(0)) for a in range(1,h+1)]
NS=len(sym); cd=lambda i,j:min((i-j)%k,(j-i)%k)
# one ring
def good1(s): 
    D=[cd(i,j) for i,j in itertools.combinations(s,2)]; return len(set(D))==len(D)
one=next(((0,)+s for s in itertools.combinations(range(1,k),n-1) if good1((0,)+s)),None)
print("k",k,"one ring:", "%d-free"%n if one is None else "rainbow %s"%(one,))
if one is not None: sys.exit(n==5 and k<=20)
if n==5 and k>20: sys.exit(1)
W=set()
rb={}
for r in range(1,n): rb[r]=[s for s in itertools.combinations(range(k),r) if good1(s)]
for r in range(1,n):
    for s in rb[r]:
        if s[0]!=0: continue
        for t in rb[n-r]:
            ms=[(j-i)%k for i in s for j in t]
            if len(set(ms))<len(ms): continue
            W.add(tuple(sorted(ms+[k-1+cd(i,j) for i,j in itertools.combinations(s,2)]+[k-1+h+cd(i,j) for i,j in itertools.combinations(t,2)])))
print(" generic rainbow types:",len(W))
if not W: print(" EVERY z is good (2 free parameters)"); sys.exit()
W=np.array(sorted(W),dtype=int)
def plane(p): a,b=sym[p[0]],sym[p[1]]; return [a[i]-b[i] for i in range(4)]
prs=list(itertools.combinations(range(NS),2)); P={p:plane(p) for p in prs}
fl=np.array([[float(x) for x in P[p]] for p in prs])
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def same(p,q):
    a,b=P[p],P[q]; return all(iszero(a[i]*b[j]-a[j]*b[i]) for i in range(4) for j in range(i))
def classof(p):  # all coincidences with the same plane
    f=fl[prs.index(p)]; i=np.argmax(abs(f)); res=np.abs(fl*f[i]-np.outer(fl[:,i],f)).max(1)
    return [prs[j] for j in np.nonzero(res<1e-9)[0] if same(p,prs[j])]
def nohit(ps,w):  # rows of w that contain no pair of ps
    M=np.zeros((len(w),NS),bool); M[np.arange(len(w))[:,None],w]=True
    bad=np.zeros(len(w),bool)
    for a,b in ps: bad|=M[:,a]&M[:,b]
    return w[~bad]
def section(p): # sign of (radius^2) of the plane section (lines: 1)
    a,b,g,d=P[p]
    if iszero(b): return 0 if (iszero(g) and iszero(d)) else 1
    return sgn(g*g+d*d-4*a*b)
def meet(p,q):
    a,b=P[p],P[q]; n1,n2=a[1:],b[1:]; Q=cross(n1,n2)
    if all(iszero(v) for v in Q): return []
    N=sum(v*v for v in Q); c1=cross(n2,Q); c2=cross(Q,n1)
    X=[(-a[0]*c1[i]-b[0]*c2[i]) for i in range(3)] # times N
    A=Q[1]*Q[1]+Q[2]*Q[2]; B=2*(X[1]*Q[1]+X[2]*Q[2])-Q[0]*N; Cc=X[1]*X[1]+X[2]*X[2]-X[0]*N # eq A t^2+B t+Cc=0, point=(X+tQ)/N
    if iszero(A): ts=[-Cc/B]
    else:
        D=B*B-4*A*Cc; s=sgn(D)
        if s<0: return []
        r=D.sqrt() if s>0 else arb(0); ts=[(-B+r)/(2*A),(-B-r)/(2*A)] if s>0 else [-B/(2*A)]
    return [((X[1]+t*Q[1])/N,(X[2]+t*Q[2])/N) for t in ts]
def good(z): # False only if some 5-set has all distances separated by >1e-7 (relative to scale)
    x,y=z; u=x*x+y*y; v=np.array([float(s[0]+s[1]*u+s[2]*x+s[3]*y) for s in sym]); scale=1+float(u)
    R=np.sort(v[W],axis=1); return not ((R[:,1:]-R[:,:-1]).min(1)>1e-7*scale).any()
curves=[]; 
def few(w):  # row with fewest admissible pairs
    return w[0]
pts=[];fam=[]; done=set()
for p in itertools.combinations(W[0],2):
    p=tuple(int(v) for v in p)
    s=section(p)
    if s<0: continue
    if s==0:   # single point (circle of radius 0) 
        a,b,g,d=P[p]
        if iszero(b): continue   # constant<>0: empty
        z=(-g/(2*b),-d/(2*b)); pts.append(z); continue
    cl=classof(p); key=min(cl)
    if key in done: continue
    done.add(key); w=nohit(cl,W)
    if len(w)==0: fam.append(p); continue
    for q in itertools.combinations(w[0],2): pts+=meet(p,tuple(int(v) for v in q))
print(" curves branched",len(done)," points tested",len(pts))
L={}
for z in pts:
    if iszero(z[0]) and iszero(z[1]): continue
    r=float((z[0]*z[0]+z[1]*z[1]).sqrt())
    th=float(arb.atan2(z[1],z[0]))%(2*np.pi/k); th=min(th,2*np.pi/k-th)
    if abs(r-1)<1e-12 and th<1e-12: continue
    if r>1: key=(round(1/r,9)+0.,round(th*k/np.pi,9)+0.)
    else: key=(round(r,9)+0.,round(th*k/np.pi,9)+0.)
    if key in L: continue
    if good(z): L[key]=z
other=False; ft=set()   # families: only lines through 0; twist of the line modulo pi/k
for p in fam:
    a,b,g,d=P[p]
    if iszero(a) and iszero(b):
        t=float(arb.atan2(g,-d))*k/np.pi; assert abs(t-round(t))<1e-9; ft.add(round(t)%2)
    else: other=True; print(" family NOT a line through 0:",p,[round(float(v),5) for v in P[p]])
print(" one-parameter families (lines through 0), twist in units pi/k:",sorted(ft))
def onaxis(z):  # Im z^k = 0 in 600 digits
    a,b=arb(1),arb(0)
    for _ in range(k): a,b=a*z[0]-b*z[1],a*z[1]+b*z[0]
    return b.contains(0) and abs(b)<TH
ray=[q for q in L if q[1] in ft and onaxis(L[q])]; iso=sorted(set(L)-set(ray))
print(" isolated (ratio<=1, twist in units pi/k):",len(iso),iso)
if n==5: # the lists of Section 4
    exp={8:([0,1],[]),9:([0,1],[]),10:([1],[(.381966011,0.),(.618033989,0.)]),12:([],[(.51763809,1.)])}.get(k,([],[]))
else: exp=([],[])
ok=sorted(ft)==exp[0] and iso==exp[1] and not other; print(" AS STATED" if ok else " *** DIFFERENT FROM THE STATED LIST"); sys.exit(not ok)
