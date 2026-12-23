# lines a=2b and a=3b, one parameter t=tan(b/2). exact part: systems, ranks, special b
import sys,itertools,pickle
from flint import fmpz_poly, fmpq_poly, arb, ctx as fctx
import systems as Sy
from collections import Counter
from math import tan,pi,atan
def run(kk):
    pos={2:[-2,-1,0,1,2],3:[-3,-1,0,1,3]}[kk]
    def lb(i,j): return pos[j]-pos[i]
    sub={}
    for (i,j),v in Sy.lab.items(): sub[v]=str(lb(i,j))
    grp={}
    for i,j in itertools.combinations(range(5),2): grp.setdefault(pos[i]+pos[j],[]).append((i,j))
    bg=[tuple(v) for k,v in grp.items() if k!=0]
    # note: axis bisector excluded; a system also may use the coincidence
    sys_=Sy.systems(sub,bg)
    t=fmpz_poly([0,1]); q=1+t*t; K=6 if kk==3 else 4
    re=[fmpz_poly([1])];im=[fmpz_poly([0])]
    for k in range(K):
        a,b=re[-1],im[-1]; re.append(a*(1-t*t)-b*2*t); im.append(b*(1-t*t)+a*2*t)
    QK=q**K
    c=lambda k: re[abs(k)]*q**(K-abs(k)); s=lambda k:(im[abs(k)]*q**(K-abs(k)))*(1 if k>=0 else -1)
    z0=fmpz_poly([0])
    def rows(sy):
        g,f=sy;R=[]
        if g: i,j=g[0]; R.append((z0,c(pos[i])-c(pos[j]),s(pos[i])-s(pos[j]),z0,('B',)+g))
        for i in range(5):
            if f[i]: R.append((QK,-2*c(pos[i]),-2*s(pos[i]),2*QK-2*c(int(f[i])),('C',pos[i],int(f[i]))))
        return R
    det3=Sy.det3
    two=[];spec={}
    tmax=tan(pi/8) if kk==2 else tan(pi/12)
    ranks=Counter()
    for sy in sys_:
        R=rows(sy); base=None
        for tr in itertools.combinations(R,3):
            if det3(*tr)!=0: base=tr;break
        if base is None: two.append(tuple(r[4] for r in R)); ranks[('rank2',len(R))]+=1; continue
        ranks[('rank3',len(R))]+=1
        D=det3(*base); g=D
        col=lambda k:[tuple(r[3] if m==k else r[m] for m in range(3)) for r in base]
        N=[det3(*col(k)) for k in range(3)]
        for n in N: g=g.gcd(n)
        D,Nu,Nx,Ny=[x//g for x in [D]+N]
        # does D vanish in range? D/ (1+t^2 powers)
        for f_,e in D.factor()[1]:
            for r,_ in f_.complex_roots():
                if r.imag.contains(0) and 0<float(r.real.mid())<tmax-1e-12: ranks['D zero in range '+str(sorted(str(b[4]) for b in base))+str(atan(float(r.real.mid()))*360/pi)]+=1
        P=[Nu*D-D*D-Nx*Nx-Ny*Ny]
        for r in R:
            if not any(r is o for o in base): P.append(r[0]*Nu+r[1]*Nx+r[2]*Ny-r[3]*D)
        G=z0
        for p in P: G=G.gcd(p)
        if G==0:
            ranks['identical '+('circle' if Nu==2*D else 'axis' if Ny==0 else 'OTHER')]+=1
            if Nu!=2*D and Ny!=0: print('OTHER identical',sy)
            continue
        for f_,e in G.factor()[1]:
            for r,_ in f_.complex_roots():
                if r.imag.contains(0) and 0<float(r.real.mid())<tmax-1e-13:
                    if (Ny%f_)==0 if False else (fmpq_poly(Ny)%fmpq_poly(f_))==0: break
                    if (fmpq_poly(Nu-2*D)%fmpq_poly(f_))==0: break
                    L=spec.setdefault(str(f_),[f_,[], []])
                    for D1,X1,Y1 in L[1]:
                        if fmpq_poly(Nx*D1-X1*D)%fmpq_poly(f_)==0 and fmpq_poly(Ny*D1-Y1*D)%fmpq_poly(f_)==0: break
                    else: L[1].append((D,Nx,Ny))
                    break
    print('a=%db'%kk,len(sys_),'minimal systems',dict(ranks))
    pts=[]
    for k,(f_,L,_) in spec.items():
        for r,_ in f_.complex_roots():
            x=float(r.real.mid())
            if r.imag.contains(0) and 0<x<tmax-1e-13: pts.append((x,len(L)))
    pts.sort(); print(len(pts),'special b; max z at one',max(n for _,n in pts),'(deg b,n):',[(round(atan(x)*360/pi,4),n) for x,n in pts])
    print(len(two),'rank-2 systems'); 
    pickle.dump((two,pts),open('line%d.pkl'%kk,'wb')); return two
if __name__=='__main__':
    for kk in (2,3):
        for w in run(kk): print('  ',w) if kk==3 else None
