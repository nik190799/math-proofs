# Exact number of places at the irrational special ratios of the 20 types of line7.txt (numbers from 0) for which seven_join.py asks (Lemma 14), and of {0,+-a,+-b,+-c} with c=a+b or 2c=a+b (Lemma 15).
# usage: irrational.py line7.txt        (also reads deglines.txt, left7.txt from seven_join.py and lines_left.txt from lines.py)
# At a special ratio tau, a root of an irreducible polynomial f of degree 2 or 3 with integer coefficients, the abscissa h of a place and the square y2 of its height lie in
# K=Q(tau). They are computed and compared in K. Signs are taken from a rational approximation of tau with error below 2^-300; that the value exceeds 2^-150 is checked.
TARGET=129      # |S| <= TARGET is to be proved
import sys,os,hashlib,itertools as I
from fractions import Fraction as F
import sympy as sp
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../five'); sys.path.insert(0,HERE)
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
from off_line import family,param,parse
from lines import classes,points
class Fld:
    def __init__(s,f,t): s.f=[F(c,f[-1]) for c in f[:-1]]; s.d=len(f)-1; s.t=t
    def c(s,*v): return tuple(map(F,v))+(F(0),)*(s.d-len(v))
    def mul(s,p,q):
        r=[F(0)]*(2*s.d-1)
        for i,x in enumerate(p):
            if x:
                for j,y in enumerate(q): r[i+j]+=x*y
        for k in range(2*s.d-2,s.d-1,-1):
            for i in range(s.d): r[k-s.d+i]-=r[k]*s.f[i]
        return tuple(r[:s.d])
    def inv(s,p):      # solve p*q=1
        n=s.d; e=[s.mul(p,tuple(F(i==j) for i in range(n))) for j in range(n)]; M=[[e[j][i] for j in range(n)]+[F(i==0)] for i in range(n)]
        for i in range(n):
            k=next(k for k in range(i,n) if M[k][i]); M[i],M[k]=M[k],M[i]; M[i]=[x/M[i][i] for x in M[i]]
            for k in range(n):
                if k!=i: M[k]=[x-M[k][i]*y for x,y in zip(M[k],M[i])]
        q=tuple(r[-1] for r in M); assert s.mul(p,q)==s.c(1); return q
    def val(s,p):      # rational approximation
        v=F(0)
        for x in reversed(p): v=v*s.t+x
        return v
    def sgn(s,p):
        if not any(p): return 0
        v=s.val(p); assert abs(v)>F(1,2**150); return 1 if v>0 else -1
ad=lambda p,q:tuple(x+y for x,y in zip(p,q)); sb=lambda p,q:tuple(x-y for x,y in zip(p,q)); sc=lambda p,k:tuple(x*k for x in p)
def roots(f):          # rational approximations of the real roots
    x=sp.symbols('x'); po=sp.Poly(list(reversed(f)),x); need(po.is_irreducible and len(f)>2,'irreducible'); ev=lambda t:sum(c*t**i for i,c in enumerate(f)); out=[]
    for (l,h),m in po.intervals():
        l,h=F(int(l.p),int(l.q)),F(int(h.p),int(h.q)); sl=ev(l)>0; assert ev(l)*ev(h)<0
        while h-l>F(1,2**300):
            m=(l+h)/2
            if (ev(m)>0)==sl: l=m
            else: h=m
        out.append(l)
    need(len(out)==po.count_roots(),'roots'); return out
def places(K,w):       # w: points in K
    n=len(w); need(len(set(w))==n,'points coincide'); wf=[float(K.val(x)) for x in w]; D={}
    for i,j in I.combinations(range(n),2): e=sb(w[i],w[j]); D[i,j]=e if K.sgn(e)>0 else sc(e,-1)
    e2={e:K.mul(e,e) for e in D.values()}; f2={e:float(K.val(x)) for e,x in e2.items()}; Rs=[]
    for R in I.combinations(range(n),4):
        d=[D[p] for p in I.combinations(R,2)]
        if len(set(d))==6: Rs.append((R,frozenset(sc(ad(w[i],w[j]),F(1,2)) for i,j in I.combinations(R,2)),d))
    size=max(wf)-min(wf); tol=1e-7*size**2      # a fast test first; only what passes it is compared exactly
    def ok(h,y2):
        hf,yf=float(K.val(h)),float(K.val(y2)); r=[(hf-x)**2+yf for x in wf]; ex={}
        for R,M,d in Rs:
            if h in M: continue
            hit=False
            for i in R:
                for e in d:
                    if abs(r[i]-f2[e])<tol:
                        if i not in ex: u=sb(h,w[i]); ex[i]=ad(K.mul(u,u),y2)
                        if ex[i]==e2[e]: hit=True; break
                if hit: break
            if not hit: return False
        return True
    cur=lambda Z:[('L',m) for m in Z[1]]+[('C',i,e) for i in Z[0] for e in Z[2]]; has=lambda c,Z:c[1] in Z[1] if c[0]=='L' else c[1] in Z[0] and c[2] in Z[2]
    pts=set(); seen=set()
    for c in cur(Rs[0]):
        Z=next((Z for Z in Rs if not has(c,Z)),None); need(Z,'common curve')
        for e in cur(Z):
            if c[0]==e[0]=='L': continue
            if e[0]=='L' or c[0]=='L': l,q=(c,e) if c[0]=='L' else (e,c); h=l[1]
            else:
                q=c
                if c[1]==e[1]: continue
                p,r=w[c[1]],w[e[1]]; h=K.mul(ad(sb(e2[c[2]],e2[e[2]]),sb(K.mul(r,r),K.mul(p,p))),K.inv(sc(sb(r,p),2)))
            u=sb(h,w[q[1]]); y2=sb(e2[q[2]],K.mul(u,u))
            if (h,y2) in seen: continue
            seen.add((h,y2))
            if K.sgn(y2)>0 and ok(h,y2): pts.add((h,y2))
    return pts
if __name__=='__main__':
    need(hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest()=='b3a4a4d22ef9cb9f9ac8af82a65a077c0c7f7135437900656cac11552cb3e69d','list')
    L=[l for l in open(sys.argv[1]) if l.startswith('G mode1') and l.count('(')==7]; need(len(L)==201,'types'); LN=eval(open('lines_left.txt').read()); need(all(c in classes() for c in LN),'lines'); top=0; nr=0
    for name,P in [('type %d'%k,param(*parse(L[k]))) for k in map(int,open('left7.txt').read().split())]+[('line %s'%(c,),points(c)) for c in LN]:
        zs,full,g,b,cnt,q=family(P); need(full==0,'common curve'); need(7+max(q,2*g)<=TARGET,'rational ratios, or places at every ratio: %s %d %d'%(name,q,2*g))
        for f,n in sorted(cnt.items()):
            m=2*(g+n)      # bound for the number of places at the roots of f
            if 7+m>TARGET:
                m=0
                for t in roots(f):
                    K=Fld(f,t); p=2*len(places(K,[K.c(*x) for x in P])); need(p<=2*(g+n),'more places than counted'); m=max(m,p); nr+=1
                    print(name,', ratio',round(float(t),6),', root of',f,': bound',2*(g+n),', exact number of places',p,flush=True)
                need(m>0,'no place')
            top=max(top,7+m)
        top=max(top,7+q,7+2*g)
    print('irrational ratios',nr); need(len(LN)==2,'number of lines'); need(top<=TARGET,'bound'); print('CLOSED: at most',top,'points in all at the ratios that are not special or irrational')
