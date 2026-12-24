# family a = 120: {0,+-120,+-t}, 0<t<180 off torsion values. Coefficients x+y*o, o = e^{2 pi i/3}, x,y in Z[q].
import itertools, collections, math, time
from flint import fmpz_poly, acb, arb, ctx as fctx
from fam import *
fctx.prec=600; X=FAM['TW']; Z=fmpz_poly([0]); xx=fmpz_poly([0,1])
class W:
    __slots__='x','y'
    def __init__(s,x,y=Z): s.x,s.y=x,y
    def __add__(a,b): return W(a.x+b.x,a.y+b.y)
    def __sub__(a,b): return W(a.x-b.x,a.y-b.y)
    def __mul__(a,b): t=a.y*b.y; return W(a.x*b.x-t,a.x*b.y+a.y*b.x-t)
    def z(a): return a.x==0 and a.y==0
    def N(a): return a.x*a.x-a.x*a.y+a.y*a.y
    def at(a,q,o): return a.x(q)+a.y(q)*o
O=acb(0,1)*acb(3).sqrt()/2-acb(1)/2; OB=O.conjugate()
def cst(k): return W(fmpz_poly([k]))
def mono(e,s):                                     # o^(c/2) q^(m+s)
    m,c=e; assert c%2==0 and m+s>=0; p=xx**(m+s); return [W(p),W(Z,p),W(-p,-p)][c//2]
def row(c,s=3):                                    # times q^s ; unknown V=|z|^2,w,wb
    e0=mono((0,0),s); zz=cst(0)
    if c[0]=='L': return [zz,zz-e0,mono(c[1],s),zz]
    _,i,g=c; return [e0,zz-mono(neg(X[i]),s),zz-mono(X[i],s),e0-mono(g,s)-mono(neg(g),s)]     # 2-2cos-1
def det3(M): return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
def solve(R):
    M=[r[:3] for r in R]; D=det3(M); s=[]
    for k in range(3):
        N=[list(m) for m in M]
        for t in range(3): N[t][k]=R[t][3]
        s.append(det3(N))
    return D,s
TORT=(40,60,80,120,160); RT={}; GEN=[]
def roots(p):
    k=str(p)
    if k not in RT:
        RT[k]=[]
        for r,_ in p.complex_roots():
            if (abs(r)-1).contains(0) and r.imag>0:
                d=r.arg()*180/arb.pi()
                if any(d.contains(t) for t in TORT): assert (xx**360-1)%p==0; continue     # a root of unity in a ball of radius << 1 degree: the torsion value
                RT[k].append(r)
    return RT[k]
def zero(e,q,f):                                   # proved e(q,o)=0
    if e.z(): return True
    return e.at(q,O).contains(0) and e.N()%f==0 and not e.at(q,OB).contains(0)
T,S=systems(X); info=collections.Counter(); at=collections.defaultdict(list); PO={}
for L,ps,ch in S:
    c=([('L',L)] if L is not None else [])+[('C',)+y for y in ch]; R=[row(y) for y in c]; base=None
    assert len(c)>=3
    for tr in itertools.combinations(range(len(c)),3):
        if not det3([R[u][:3] for u in tr]).z(): base=tr; break
    assert base is not None,('rank 2',c)
    D,(V,w,wb)=solve([R[u] for u in base]); 
    for f,_ in D.N().factor()[1]:
        for q in roots(f): assert not D.at(q,O).contains(0),('D=0',c)
    es=[w*wb-V*D]+[R[u][0]*V+R[u][1]*w+R[u][2]*wb-R[u][3]*D for u in range(len(c)) if u not in base]
    es=[e for e in es if not e.z()]
    if not es:
        if (V-D).z() or (w-wb).z(): info['identical on circle/axis']+=1
        else:
            info['identical, off']+=1
            if not any((w*y[3]-y[1]*D).z() for y in GEN): GEN.append((V,w,wb,D)); print('   point for every t:',c)
        continue
    info['isolated']+=1; G=Z
    for e in es: G=G.gcd(e.N())
    for f,_ in G.factor()[1]:
        for k,q in enumerate(roots(f)):
            if all(e.at(q,O).contains(0) for e in es): at[str(f),k].append((V,w,wb,D)); PO[str(f)]=f
res=[]
for (s,k),v in at.items():
    v=GEN+v
    f=PO[s]; q=RT[s][k]; o=[]
    for V,w,wb,D in v:
        if zero(V-D,q,f) or zero(w-wb,q,f): continue
        if not any(zero(w*y[1]-y[0]*D,q,f) for y in o): o.append((w,D))
    res.append((len(o),round(math.degrees(math.atan2(float(q.imag.mid()),float(q.real.mid()))),6),s[:60]))
res.sort(reverse=True); print('points for every t (included in the counts):',len(GEN)); print('TW scalene',len(T),'systems',len(S),dict(info),'special t:',len(res),'MAX points',res[0][0]); print(sorted(collections.Counter(r[0] for r in res).items())); print(*res[:12],sep='\n')
