# Lemma 15: which points near l and far out are impossible if one more point y of S is given.
# given.py MODEL STATE OUT. MODEL: near/far model (report.py model), STATE: live places (special.cpp). OUT is read by elim.cpp:
#  "T n" number of near and far types; "N i m c w", "FAR i name": their meaning; "S g w k types..": a set of types that can occur together at one half integer (group g), at most w points;
#  "G g 2m": site of the group (999: far); "X a b": two types that exclude one another; for every different y: "Y id killed-types(hex) n a b a b ..": types and pairs that are impossible;
#  "I id": one line per live place; "END"
import sys,json,os
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import sqrt,floor,sin,cos,pi
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)));import near,circles
dd=lambda q:{abs(x-y) for x,y in combinations(q,2)}
class Y:
    def __init__(s,A,kind,X=None,H=None,box=None,curve=None): # curve: ('L',c) or ('C',t0,r)
        s.A=A;s.kind=kind;s.X=X;s.H=H;s.box=box;s.curve=curve
        if kind==1:
            x=float(X);h=sqrt(float(H));s.box=(x-1e-9,x+1e-9,h-1e-9,h+1e-9);s.q={t:(X-t)**2+H for t in A}
        s.r={float(t):s.dist(float(t)) for t in A}
    def dist(s,p): # range of |y-(p,0)|
        x0,x1,y0,y1=s.box;a=0 if x0<=p<=x1 else min(abs(x0-p),abs(x1-p));b=max(abs(x0-p),abs(x1-p));return (sqrt(a*a+y0*y0)-1e-9,sqrt(b*b+y1*y1)+1e-9)
    def good(s,q): # all distances of q+y different (q a set of points of A with different distances)
        if s.kind==1:
            v=[s.q[t] for t in q]+[d*d for d in dd(q)];return len(set(v))==len(v)
        if s.kind==2:return True
        if s.curve[0]=='L':return not any(2*s.curve[1]-t in q and 2*s.curve[1]!=2*t for t in q)
        return not(s.curve[1] in q and s.curve[2] in dd(q))
WIDE=set();UNITS={} # m -> sectors [pi*u/32,pi*(u+1)/32] of D(m) that are counted by Lemma 6
def rho(A,m,c,st): # points of type c counted at m lie within rho of m
    if m in st or m not in A:return .125
    if c is None and m in UNITS:return .125
    return .0625 if c is None or (m,c) in WIDE else .016
gap=lambda a,b,e:a[0]-b[1]>e or b[0]-a[1]>e
def zok(y,q,m,c,rh): # q (2 or 3 points of A, m not in q) + y + z, z of type c near m: no coincidence with z. Set of limits (interval, error)
    if not near.usable(q,m,c) if len(q)==3 else (m in q or len({abs(m-t) for t in q})<len(q) or (iscircle(c) and c in q and abs(m-c) in dd(q))):return False
    e=rh+1e-9;zy=y.dist(float(m))
    for t in q:
        zt=(float(abs(m-t)),)*2
        if not gap(zy,zt,2*e):return False
        if not all(gap(zt,y.r[float(u)],e) for u in q):return False
        # |zt| against |uv|: equal limits are no coincidence for the type (usable), different limits differ by >= 1/2
    if not all(gap(zy,y.r[float(u)],e) for u in q):return False
    return all(gap(zy,(float(d),)*2,e) for d in dd(q))
def iscircle(c):return c not in(None,"L")
class Ctx:
    def __init__(s,A,y,st):
        s.A=A;s.y=y;s.st=st;s.TR=[q for q in near.goods(A) if y.good(q)];s.P=[q for q in combinations(A,2) if y.good(q)];s.c1={};s.zk={}
    def kill(s,m,c): # Lemma 15 (i)
        k=(m,c)
        if k not in s.c1:s.c1[k]=s.killA(m,c) or any(zok(s.y,q,m,c,rho(s.A,m,c,s.st)) for q in s.TR)
        return s.c1[k]
    def killA(s,m,c): # Lemma 15 (i'), m in A: a good T containing m (not c) with T+y good leaves only |zy|=|my|, and the second point of that circle on the curve of z is not within rh of m
        if m not in s.A or not s.mid():return False
        rh=rho(s.A,m,c,s.st);e=rh+1e-9;x0,x1,h,_=s.y.box;ym=s.y.r[float(m)];X=max(abs(x0-float(m)),abs(x1-float(m)))
        if iscircle(c):ok=float(abs(m-c))*h/s.y.r[float(c)][1]>rh/2*1.01
        elif c=="L":ok=2*h>rh*1.01
        else:ok=h*cos(pi/64)-X*sin(pi/64)>rh/2*1.01
        if ok and c is None and m in UNITS: # z may also lie in one of the sectors (direction phi, or -phi below l): |(y-m).u(phi)|>rh/2 needed; sampled, Lipschitz constant |y-m|
            R=s.y.r[float(m)][1];h1=s.y.box[3]
            for u in UNITS[m]:
                for k in range(8):
                    p=pi*(u+(k+.5)/8)/32;cp=cos(p);a0,a1=sorted(((x0-float(m))*cp,(x1-float(m))*cp));lo=a0+h*sin(p);hi=a1+h1*sin(p);lo2=a0-h1*sin(p);hi2=a1-h*sin(p);d=R*pi/512*1.01+rh/2*1.01
                    if not((lo>d or hi<-d) and (lo2>d or hi2<-d)):return False
        if not ok:return False
        for q in s.TR:
            if m not in q or c in q:continue
            o=[t for t in q if t!=m];f=lambda x:(float(x),)*2
            if not all(gap(f(abs(m-t)),s.y.r[float(u)],e) for t in o for u in q):continue     # |zt| against |yu|
            if not all(gap(ym,f(d),2*e) for d in dd(q)) or not all(gap(ym,s.y.r[float(t)],e) for t in o):continue   # |zy|
            if not all(s.y.r[float(u)][0]>2*e for u in q):continue      # |zm|<=rh is smaller than everything else
            return True
        return False
    def z2(s,q,m,c):
        k=(q,m,c)
        if k not in s.zk:s.zk[k]=zok(s.y,q,m,c,rho(s.A,m,c,s.st))
        return s.zk[k]
    def pair(s,m,a,n,b): # Lemma 15 (ii): {t1,t2,y,z,z'}
        e1=rho(s.A,m,a,s.st);e2=rho(s.A,n,b,s.st);e=e1+e2+1e-9;mn=(float(abs(m-n)),)*2;f=lambda x:(float(x),)*2;ym=s.y.dist(float(m));yn=s.y.dist(float(n))
        if not(gap(ym,yn,e) and gap(mn,ym,e+e1) and gap(mn,yn,e+e2)):return False
        for q in s.P:
            if not(s.z2(q,m,a) and s.z2(q,n,b)):continue
            if not all(gap(f(abs(m-t)),f(abs(n-u)),e) for t in q for u in q):continue
            if not all(gap(f(abs(m-t)),yn,e+0) and gap(f(abs(n-t)),ym,e+0) for t in q):continue
            if not all(gap(mn,f(abs(m-t)),e+e1) and gap(mn,f(abs(n-t)),e+e2) and gap(mn,s.y.r[float(t)],e) for t in q):continue
            if not gap(mn,f(abs(q[0]-q[1])),e):continue
            return True
        return False
    def farline(s,c): # Lemma 15 (iii): z=(c,H) far out, only |zt|=|zt'| for t,t' symmetric about c; |zy|=|zt| impossible
        x0,x1,y0,y1=s.y.box;w=float(s.A[4]);X=max(abs(x0-float(c)),abs(x1-float(c)))
        return s.mid() and 1000*y0>y1*y1+X*X+w*w and any(len({abs(t-c) for t in q})==3 for q in s.TR)
    def mid(s): # y is neither close to l nor far out
        w=float(s.A[4]);x0,x1,y0,y1=s.y.box;return y0>.02 and y1<6*w and x0>-5*w and x1<6*w
    def cones(s): # (iv) z far, nonspecial: |zy|=|zt| for at most one t
        return s.mid() and bool(s.TR) and not set.intersection(*map(set,s.TR))
def items(state,A):
    L=[l.split() for l in open(state)];assert L[-1]==["END"] and [F(x) for x in L[0][1:]]==A
    cur=[]   # special curves in the order of special.cpp
    seen=set()
    for i in range(5):
        for j in range(i):
            if ('L',A[i]+A[j]) not in seen:seen.add(('L',A[i]+A[j]));cur.append(('L',(A[i]+A[j])/2))
    for k in range(5):
        for i in range(5):
            for j in range(i):
                if (k,A[i]-A[j]) not in seen:seen.add((k,A[i]-A[j]));cur.append(('C',A[k],A[i]-A[j]))
    for l in L[1:-1]:
        assert l[0] in('I','P','V','W'),l
        if l[0]=='W':continue
        v=l[1:] if l[0] in 'IV' else l[3:];kd,cu=int(v[0]),int(v[1]);X=F(int(v[6]),int(v[7]));H=F(int(v[8]),int(v[9]));b=[float(t) for t in v[10:14]]
        yield l[0],Y(A,kd,X if kd==1 else None,H if kd==1 else None,b,cur[cu] if kd==0 else None)
if __name__=="__main__":
    M=json.load(open(sys.argv[1]));WIDE|={(F(m),F(c)) for m,c in M["wide"]};UNITS.update((F(m),u) for m,u in M["units"]);A=[F(x) for x in M["A"]];st=set(near.strongs(A));w=A[4]
    if all(A[i]+A[4-i]==w for i in range(5)): # sectors made symmetric
        for m in {*UNITS,*(w-m for m in UNITS)}:UNITS[m]=sorted({*UNITS.get(m,()),*(31-u for u in UNITS.get(w-m,()))})
    Ts=[F(m) for m in M["Ts"]];Es=[(F(m),F(c),k) for m,c,k in M["Es"]];Ls=[F(c) for c in M["Ls"]];V={F(c):k for c,k in M["V"]};closed={(F(m),F(c)) for m,c in M["closed"]};disc=set(UNITS);TR=near.goods(A);W={}
    for m in near.strongs(A):
        for c in near.types(A,m):
            if (m,c) not in closed:W[m,c]=2
    for m in Ts:
        if (m,None) not in W:W[m,None]=2 if near.only_mirror(TR,m,None,None) else near.disccap(A,m) if near.onecircle(A,m) or m in disc else near.pmax(A,m)
    for m,c,k in Es:
        if (m,c) not in W:W[m,c]=2 if near.only_mirror(TR,m,c,c) else k
    for m in Ls:
        if not near.strong(A,m):W[m,"L"]=2 if near.only_mirror(TR,m,"L","L") else 6
    isc=iscircle
    SR={};NC={(F(m),None):5 for m in (1,2,3)} if A==[0,1,2,3,4] else {}
    ms=sorted({m for m,_ in W});ty=list(W);ix={x:i for i,x in enumerate(ty)};S=[]
    for m in ms:
        tm=[c for x,c in W if x==m];cs=[c for c in tm if isc(c)];bad2={(a,b) for a,b in combinations(tm,2) if near.only_mirror(TR,m,a,b)}
        for r in range(1,len(tm)+1):
            for X in combinations(tm,r):
                if any(p in bad2 for p in combinations(X,2)):continue
                k=sum(W[m,c] for c in X)
                if m.denominator==1: # Lemma 4 (several circles at an integer m), Lemma 8 (NC)
                    cc=tuple(c for c in X if isc(c));t=SR.setdefault(m,circles.table(A,m,sorted(cs)))[tuple(sorted(cc))] if cc else 0
                    if cc and not t:continue
                    k=min(t,sum(W[m,c] for c in cc))+sum(NC.get((m,c),W[m,c]) for c in X if not isc(c))
                S.append((m,k,[ix[m,c] for c in X]))
    def free(m,c,mid=None,fam=None):
        sym=lambda q,x:any(2*x-t in q and 2*x-t!=t for t in q);onx=c=="L" or (c is None and m not in A)
        U=[set(q) for q in TR if not(isc(c) and c in q and abs(m-c) in near.dd(q)) and not(onx and sym(q,m)) and not(mid is not None and sym(q,mid))]
        if fam is not None: # direction of the far point (Lemma 12, far against near): t!=m only if it is nearly vertical, t=m (circle types, L) only if it is nearly parallel to l
            return bool(U) and not any(all(t in q for q in U) and (fam=="90" if t!=m else fam=="0") for t in A)
        return bool(U) and not any(all(t in q or (mid is not None and 2*mid-t in q) for q in U) for t in A)
    n0=len(ty);far=([(("fam",f),None,k) for f,k in M["far"].items()] if isinstance(M["far"],dict) else [("cone",None,M["far"])] if M["far"] else [])+[("line",c,k) for c,k in V.items()];X0=[]
    for a,b in combinations(range(n0),2):
        if ty[a][0]!=ty[b][0] and near.excl(TR,ty[a][0],ty[a][1],ty[b][0],ty[b][1]):X0.append((a,b))
    for i,(f,mid,k) in enumerate(far):
        S.append((1000+i,k,[n0+i]));X0+=[(a,n0+i) for a in range(n0) if free(ty[a][0],ty[a][1],mid,f[1] if f[0]=="fam" else None)]
    X0+=[(n0+i,n0+j) for i,j in combinations(range(len(far)),2) if far[i][0][0]=='fam'==far[j][0][0] and {far[i][0][1],far[j][0][1]} not in({'90','30'},{'0','60'})]
    assert n0+len(far)<=128
    with open(sys.argv[3],"w") as f:
        f.write(f"T {n0+len(far)}\n");gid={}
        for i,(m,c) in enumerate(ty):f.write(f"N {i} {m} {c} {W[m,c]}\n")
        for i,(a,c,k) in enumerate(far):f.write(f"FAR {n0+i} {a[1] if isinstance(a,tuple) else a} {c} {k}\n")
        for m,k,X in S:f.write(f"S {gid.setdefault(m,len(gid))} {k} {len(X)} {' '.join(map(str,X))}\n")
        for m,g in gid.items():f.write(f"G {g} {999 if m>=1000 else int(2*m)}\n")   # 2m of the group (site) for Lemma 9; 999: far
        for a,b in X0:f.write(f"X {a} {b}\n")
        done={tuple(x) for x in X0};P0=[(a,b) for a,b in combinations(range(n0),2) if ty[a][0]!=ty[b][0] and (a,b) not in done]
        ids={};g=128.
        for k,y in items(sys.argv[2],A):
            if y.kind==1:K=(y.X,y.H)
            else:
                x0,x1,y0,y1=y.box;K=(y.kind,y.curve,floor(x0*g),floor(x1*g),floor(y0*g),floor(y1*g))
                if K not in ids:y.box=(K[2]/g,(K[3]+1)/g,K[4]/g,(K[5]+1)/g);y.r={float(t):y.dist(float(t)) for t in A}
            if K not in ids:
                ids[K]=len(ids);x=Ctx(A,y,st);kl=[x.kill(*t) for t in ty]+[(x.cones() if a=="cone" or a[0]=="fam" else x.farline(c)) for a,c,_ in far]
                P=[(a,b) for a,b in P0 if not kl[a] and not kl[b] and x.pair(ty[a][0],ty[a][1],ty[b][0],ty[b][1])]
                f.write(f"Y {ids[K]} {sum(1<<i for i,v in enumerate(kl) if v):x} {len(P)} {' '.join(f'{a} {b}' for a,b in P)}\n")
            f.write(f"I {ids[K]}\n")
        f.write("END\n")
    print("types",n0,"far",len(far),"sets",len(S),"y",len(ids))
