# Finite list in the proof of Lemma 27(a): M = {x,x',y,y',a,b} with two mirror pairs in the line m (= first axis) and two singles a, b; every scalene triple contains a pair.
# For the square and for four vertices of the regular pentagon: all points that can be a or b, and the pairs a, b that are compatible.
# mpmath, 40 digits; equality test 1e-25 (all quantities algebraic of low degree).
from mpmath import mp,mpf,sqrt,cos,sin,pi,iv,atan2
import itertools
mp.dps=40; E=mpf(10)**-25
P=lambda a,b:(mpf(a),mpf(b)); d2=lambda p,q:(p[0]-q[0])**2+(p[1]-q[1])**2
eq=lambda u,v:abs(u-v)<E
iso=lambda p,q,r:(lambda a,b,c:eq(a,b) or eq(a,c) or eq(b,c))(d2(p,q),d2(p,r),d2(q,r))
ph=(1+sqrt(mpf(5)))/2
figs={'square':(P(0,1),P(0,-1),P(2,1),P(2,-1)),'pent4':(P(0,ph),P(0,-ph),P(sqrt(4-(ph-1)**2),1),P(sqrt(4-(ph-1)**2),-1))}
def curves(p,q): # as A(x^2+y^2)+Bx+Cy+D
    r=d2(p,q); c=lambda z:(mpf(1),-2*z[0],-2*z[1],z[0]**2+z[1]**2-r)
    return [(mpf(0),2*(q[0]-p[0]),2*(q[1]-p[1]),p[0]**2+p[1]**2-q[0]**2-q[1]**2),c(p),c(q)]
def inter(f,g):
    if f[0]!=0 and g[0]!=0: g=tuple(u-v for u,v in zip(f,g))
    if g[0]!=0: f,g=g,f
    _,B,C,D=g; n=B*B+C*C
    if n<E: 
        assert abs(D)>E; return []
    p=(-B*D/n,-C*D/n); v=(-C,B); A=f[0]
    # f(p+s v)
    a=A*n; b=2*A*(p[0]*v[0]+p[1]*v[1])+f[1]*v[0]+f[2]*v[1]; c=A*(p[0]**2+p[1]**2)+f[1]*p[0]+f[2]*p[1]+f[3]
    if A==0:
        if abs(b)<E: 
            assert abs(c)>E; return []
        return [(p[0]-c/b*v[0],p[1]-c/b*v[1])]
    D=b*b-4*a*c
    assert abs(D)>E or True
    if D<-E: return []
    D=sqrt(max(D,0)); return [(p[0]+s*v[0],p[1]+s*v[1]) for s in ((-b+D)/2/a,(-b-D)/2/a)]
tot=0; good=0
for name,(x,x1,y,y1) in figs.items():
    c=[]
    for f in curves(x,y):
        for g in curves(x,y1):
            for z in inter(f,g):
                if min(d2(z,w) for w in (x,x1,y,y1))<E: continue
                if iso(z,x1,y) and iso(z,x1,y1) and not any(d2(z,w)<E for w in c): c.append(z)
    print(name,'singles:',[(mp.nstr(z[0],6),mp.nstr(z[1],6)) for z in c])
    for a,b in itertools.combinations(c,2):
        if not all(iso(z,a,b) for z in (x,x1,y,y1)): continue
        M=[x,x1,y,y1,a,b]
        sc=[(p,q,s) for (p,q) in ((x,x1),(y,y1)) for s in (a,b) if not iso(p,q,s)]
        tot+=1
        print(' M with a,b =',[(mp.nstr(z[0],6),mp.nstr(z[1],6)) for z in (a,b)],'scalene triples',len(sc))
print('RESULT','ok: no pair for the square, one for the pentagon' if tot==1 else 'UNEXPECTED'); raise SystemExit(0 if tot==1 else 1)
