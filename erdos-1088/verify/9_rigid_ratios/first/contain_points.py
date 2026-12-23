# Test data for contain.cpp: points and pairs that must be accepted, by brute force from the definition (floating point). Output: T t x y x' y' (unit circle coords, base p_k=e^{ikt})
import cmath,math,itertools,json,random,sys
random.seed(5)
eps=1e-9
def tame(q):
    d=sorted(abs(a-b) for a,b in itertools.combinations(q,2))
    return any(d[i+1]-d[i]<eps for i in range(5))
def emit(T,t,Z):
    B=[0j]+[cmath.exp(1j*k*t) for k in T]
    Z=[z for z in Z if all(abs(z-b)>1e-6 for b in B) and all(tame((z,)+c) for c in itertools.combinations(B,3))]
    m=0
    # singles are emitted as z=z' ; pairs when tame with the base
    out=[]
    for z in Z: out.append((z,z))
    for z,w in itertools.combinations(Z,2):
        if abs(z-w)>1e-6 and all(tame((z,w)+c) for c in itertools.combinations(B,2)): out.append((z,w))
    for z,w in out: print(*T,repr(t),z.real,z.imag,w.real,w.imag)
    return len(Z),len(out)
def curves(T,t):
    P=[cmath.exp(1j*k*t) for k in T]
    C=[(P[i],2*math.sin(g*t/2)) for i in range(4) for g in range(1,T[3]+1)]
    return P,C
def cc(c,r,d,s):
    D=abs(d-c); a=(D*D+r*r-s*s)/(2*D); h=r*r-a*a
    if h<-1e-12: return []
    h=math.sqrt(max(h,0)); u=(d-c)/D
    return [c+u*(a+1j*h),c+u*(a-1j*h)]
def cl(c,r,phi):
    u=cmath.exp(1j*phi); p=(c.conjugate()*u).real; q=p*p-abs(c)**2+r*r
    if q<-1e-12: return []
    q=math.sqrt(max(q,0)); return [u*(p+q),u*(p-q)]
def cands(T,t):
    P,C=curves(T,t);Z=[]
    for (c,r),(d,s) in itertools.combinations(C,2):
        if abs(c-d)>1e-9: Z+=cc(c,r,d,s)
    for (c,r) in C:
        for i,j in itertools.combinations(T,2): Z+=cl(c,r,(i+j)*t/2)
        for x in range(0,48): Z.append(c+r*cmath.exp(1j*(t/2*(x%12-6)+ (x//12)*math.pi/2)))   # lattice directions
        for x in range(4): Z.append(c+r*cmath.exp(2j*math.pi*random.random()))
    U=[]
    for z in Z:
        if all(abs(z-w)>1e-7 for w in U): U.append(z)
    return U
sets=[]
o=[0j]+[cmath.exp(2j*math.pi*k/11) for k in range(11)]; sets.append(o)
d=math.pi/180;r=2*math.sin(math.pi/12)
sets.append([0j]+[cmath.exp(30j*k*d) for k in range(4)]+[r*cmath.exp(1j*(-15+30*k)*d) for k in range(4)])
n=0;hits=0
for S in sets:
    for c in S:
        R={}
        for z in S:
            if z!=c: R.setdefault(round(abs(z-c),7),[]).append(z)
        for r,Z in R.items():
            for q in itertools.permutations(Z,4):
                th=[cmath.phase((x-c)/(q[0]-c))%(2*math.pi) for x in q]
                if not(0<th[1]<th[2]<th[3]<math.pi-1e-6): continue
                for T in ((0,1,2,3),(0,1,2,4)):
                    t=th[1]
                    if all(abs(th[k]-T[k]*t)<1e-7 for k in range(4)):
                        hits+=1; a,b=emit(T,t,[(z-c)/(q[0]-c) for z in S if z!=c])
                    f=(2*math.pi-0)
                # mirror handled by conjugation
                th=[(-x)%(2*math.pi) for x in th]
                
        S2=[z.conjugate() for z in S]; 
    # conjugated set, shape 0124 mirror
    for c in S2:
        R={}
        for z in S2:
            if z!=c: R.setdefault(round(abs(z-c),7),[]).append(z)
        for r,Z in R.items():
            for q in itertools.permutations(Z,4):
                th=[cmath.phase((x-c)/(q[0]-c))%(2*math.pi) for x in q]
                if 0<th[1]<th[2]<th[3]<math.pi-1e-6 and all(abs(th[k]-(0,1,2,4)[k]*th[1])<1e-7 for k in range(4)):
                    hits+=1; emit((0,1,2,4),th[1],[(z-c)/(q[0]-c) for z in S2 if z!=c])
print('set hits',hits,file=sys.stderr)
for T in ((0,1,2,3),(0,1,2,4)):
    L=T[3]
    for t in [math.pi/6,math.pi/9,2*math.pi/7,math.pi/12,math.pi/5,math.pi/4-1e-3,math.pi/3-1e-3,2*math.pi/9,math.pi/10,.01]+[random.uniform(.02,math.pi/L-.01) for _ in range(12)]:
        if L*t<math.pi-1e-6: print(T,t,emit(T,t,cands(T,t)),file=sys.stderr)
