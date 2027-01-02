# Last step for A={0,1,2,3,4} (chapter lines5-sets.md, Section 8). The elimination left only places within EPS of points P=(x2/2, j*sqrt(3)/2), j>=1, of the triangular lattice.
# lattice.py LIVE NX OUT      -> OUT.el : typed elements (near types of NX and the types possible at every P and its mirror image), input of forbidden.cpp (Lemma 22)
# lattice.py LIVE NX OUT FILE -> OUT.opt: options with weights (Lemma 21) and forbidden sets (FILE: output of forbidden.cpp), input of solve.cpp
# LIVE: log of elim.cpp, NX: output of given.py
import sys,math,itertools
import numpy as np
from fractions import Fraction as F_
EPS=.02
A=range(5)
GOOD=[T for T in itertools.combinations(A,3) if len({T[1]-T[0],T[2]-T[1],T[2]-T[0]})==3]
def R4(j,x2):return [(x2-2*t)**2+3*j*j for t in A]   # 4|Pt|^2, exact
def spoiled(R,ty,T): # T+y has a coincidence because of the type of y
    D={4*(u-v)**2 for u,v in itertools.combinations(T,2)}
    if ty=='X':return len({R[t] for t in T}|D)<6
    if ty=='L':return len({R[t] for t in T})<3
    if ty[0]=='C':return int(ty[1]) in T and R[int(ty[1])] in D
    return False
REJ=0;RMIN=9.   # number of rejected choices, and the smallest value of (singular value - error) among them
_PD={}
def posdef(rows,c): # exact: |MV|>c|V| for all V. The entries are replaced by multiples of 2^-44 (error < 1e-13, so the norm of M changes by less than 1e-11); M^T M-c^2 I is positive definite if all pivots of the elimination (LDL^T) are positive; fractions
    N=1<<44;M=[[round(float(x)*N) for x in r] for r in rows];k=(tuple(map(tuple,M)),c)
    if k in _PD:return _PD[k]
    n=len(M[0]);q=F_(c)+F_(1,10**10);q=int(q*q*N*N)+1;B=[[sum(r[i]*r[j] for r in M)-(q if i==j else 0) for j in range(n)] for i in range(n)];p0=1;ok=True
    for i in range(n): # elimination without fractions (Bareiss): B[i][i] is the leading minor of order i+1
        p=B[i][i]
        if p<=0:ok=False;break
        for a in range(i+1,n):
            for b in range(i+1,n):B[a][b]=(B[a][b]*p-B[a][i]*B[i][b])//p0
        p0=p
    _PD[k]=ok;return ok
class Cl:
    def __init__(s,j,x2,eps):
        s.R=R4(j,x2);s.G=GOOD;s.int={t:s.R[t] in(4,16,36,64) for t in A};s.LP=1;s.me={}
        P=np.array([x2/2,j*math.sqrt(3)/2]);s.r=[math.sqrt(x)/2 for x in s.R];s.u=[(P-np.array([t,0.]))/s.r[t] for t in A]
        s.e=1.05*eps/(min(s.r)-eps)  # | |yt|-|zs| - (y'.u_t - z'.u_s) | <= s.e*max|y'| ; same for one point
    def minsets(s,a,b): # minimal e (sets of pairs t,s with r_t=r_s) hitting all good T unspoiled by a and b
        if (a,b) in s.me:return s.me[a,b]
        U=[T for T in s.G if not spoiled(s.R,a,T) and not spoiled(s.R,b,T)];out=set()
        def go(e):
            for T in U:
                if not any(t in T and u in T for t,u in e):break
            else:out.add(frozenset(e));return
            for t in T:
                for u in T:
                    if s.R[t]==s.R[u]:go(e|{(t,u)})
        go(frozenset());s.me[a,b]=[e for e in out if not any(f<e for f in out)];return s.me[a,b]
    def consistent(s,ty,E): # ty: list of types, E: list of ((i,t),(k,u))
        n=len(ty);p={(i,t):(i,t) for i in range(n) for t in A}
        for r in set(s.R):p['P',r]=('P',r)
        def f(x):
            while p[x]!=x:x=p[x]
            return x
        def un(a,b):p[f(a)]=f(b)
        for i,a in enumerate(ty):
            if a=='X':
                for t in A:un((i,t),('P',s.R[t]))
            if a=='L':
                for t in A:
                    for u in range(t):
                        if s.R[t]==s.R[u]:un((i,t),(i,u))
            if a[0]=='C':c=int(a[1]);un((i,c),('P',s.R[c]))
        for a,b in E:un(a,b)
        for i,a in enumerate(ty):
            if a!='X':
                for t in A:
                    if s.int[t] and f((i,t))==f(('P',s.R[t])) and not(a[0]=='C' and int(a[1])==t):return False # second special circle
                    for u in range(t):
                        if s.R[t]==s.R[u] and a!='L' and f((i,t))==f((i,u)):return False # special line
                if sum(f((i,t))==f(('P',s.R[t])) for t in A)>s.LP:return False # y=P
            for k in range(i):
                if sum(f((i,t))==f((k,t)) for t in A)>s.LP:return False
        return True
    def geo(s,ty,E):
        n=len(ty);rows=[]
        def form(i,t):
            v=np.zeros(2*n);v[2*i:2*i+2]=s.u[t];return v
        for i,a in enumerate(ty):
            if a=='X':
                for k in range(2):v=np.zeros(2*n);v[2*i+k]=1;rows.append(v)
            elif a=='L':v=np.zeros(2*n);v[2*i]=1;rows.append(v)
            elif a[0]=='C':rows.append(form(i,int(a[1])))
        for (i,t),(k,q) in E:rows.append(form(i,t)-form(k,q))
        if n==1 or all(a=='X' for a in ty):return True
        M=np.array(rows) if rows else np.zeros((1,2*n))
        if len(M)<2*n:M=np.vstack([M,np.zeros((2*n-len(M),2*n))])
        U,S,V=np.linalg.svd(M);er=s.e*math.sqrt(len(rows))
        if S[2*n-1]>er+1e-9:
            if not posdef(rows,er+1e-10):raise Exception('Lemma 21: a choice is rejected by rounded numbers only')
            global REJ,RMIN;REJ+=1;RMIN=min(RMIN,S[2*n-1]-er);return False
        return True
    def options(s,tys,maxn=6):
        res=set()
        def rec(ty,E,i):
            res.add(tuple(ty))
            if len(ty)>=maxn:raise Exception('maxn')
            for k in range(i,len(tys)):
                if tys[k]=='X' and 'X' in ty:continue
                t2=ty+[tys[k]];n=len(ty)
                def pr(q,E2):
                    if q==n:rec(t2,E2,k);return
                    for e in s.minsets(ty[q],tys[k]):
                        E3=E2+[((q,t),(n,u)) for t,u in e]
                        if s.consistent(t2,E3) and s.geo(t2,E3):pr(q+1,E3)
                if s.consistent(t2,E) and s.geo(t2,E):pr(0,E)
        rec([],[],0);return sorted(res,key=lambda k:(len(k),k))
if __name__=='__main__':
    live,nx,out=sys.argv[1:4];eps=EPS;Ff=sys.argv[4] if len(sys.argv)>4 else None
    CU={};D={};maxd=0
    L=[l.split() for l in open(live)];assert any(q[:2]==['ELIM','A'] for q in L if q)
    for q in L:
        if q and q[0]=='CURVE':CU[int(q[1])]=(int(q[3]),int(q[5]),int(q[7]))
    n=0
    for q in L:
        if not q or q[0]!='LIVE':continue
        n+=1;k=int(q[3]);cu=int(q[5]);b=list(map(float,q[q.index('box')+1:]));cx,cy=(b[0]+b[1])/2,(b[2]+b[3])/2;j=round(cy/(math.sqrt(3)/2));x2=2*round(cx-.5*(j%2))+j%2
        d=max(math.hypot(u-x2/2,v-j*math.sqrt(3)/2) for u in b[:2] for v in b[2:]);assert d<eps and j>0,('place outside the lattice discs',q);maxd=max(maxd,d)
        if k==1:
            X=q[q.index('X')+1];H=q[q.index('H')+1];a,c=map(int,X.split('/'));e,f=map(int,H.split('/'));assert 2*a==x2*c and 4*e==3*j*j*f,q;t='X'
        elif k==2:t='N'
        else:
            ct,c2,r=CU[cu];t='L' if ct==0 else 'C%d'%(c2//2)
            if ct==0:assert c2==x2,q
            else:assert R4(j,x2)[c2//2]==4*r*r,q          # the curve passes through P
        D.setdefault((j,x2),set()).add(t)
    for P in list(D): # symmetric set of discs: x -> 4-x
        m=lambda t:'C%d'%(4-int(t[1])) if t[0]=='C' else t
        Q=(P[0],8-P[1]);a=D[P]|{m(t) for t in D.get(Q,())};D[P]=a;D[Q]={m(t) for t in a}
    for (j,x2) in D: # every type that is possible at P (not x=3/2,2,5/2: paid lines), whatever the list of places says
        R=R4(j,x2);D[j,x2]={'N'}|{'C%d'%t for t in range(5) if R[t] in(4,16,36,64)};nc=len(D[j,x2])-1+(x2 in range(1,8))
        if x2 in(1,2,6,7):D[j,x2].add('L')
        if nc>=2 and x2 not in(3,4,5):D[j,x2].add('X')
    EL=[]
    FAR={}
    for l in open(nx):
        q=l.split()
        if q[0]=='N':m=F_(q[2]);EL.append(['S',q[1],int(2*m),'N' if q[3]=='None' else 'L' if q[3]=='L' else 'c'+q[3],.125])
        if q[0]=='FAR':FAR[int(q[1])]=None if q[3]=='None' else int(2*F_(q[3]))   # None: a family of cones, otherwise twice the abscissa of the line
    n0=len(EL);DD={}
    for (j,x2) in sorted(D):
        for s in(1,-1):
            for t in sorted(D[j,x2]):DD.setdefault((j,x2,s),{})[t]=len(EL);EL.append(['K',len(EL),j,x2,s,t.replace('C','c'),0. if t=='X' else eps])
    if not Ff:
        with open(out+'.el','w') as f:
            for e in EL:f.write(' '.join(map(str,e))+'\n')
        print('places',n,'largest distance to the lattice point %.5f'%maxd,'discs',len(D),'elements',len(EL));sys.exit()
    O=[];F=set();assert min(FAR,default=n0)==n0;mp=lambda x:x if x<n0 else 200+x
    for l in open(nx):
        q=l.split()
        if q[0]=='S':O.append((int(q[1]),int(q[2]),[mp(int(a)) for a in q[4:]]))
        if q[0]=='X':F.add(tuple(sorted((mp(int(q[1])),mp(int(q[2]))))))
    assert len(EL)<200
    for g,((j,x2,s),d) in enumerate(sorted(DD.items())):
        R=R4(j,x2);r=[math.sqrt(x)/2 for x in R];gap=min([abs(a-b) for a in r for b in r if abs(a-b)>1e-9]+[abs(a-k) for a in r for k in range(1,5) if abs(a-k)>1e-9]+[min(r)-2*eps]);assert gap>4*eps
        C={}
        for x in Cl(j,x2,eps).options(sorted(d),12):
            k=tuple(sorted(set(x)))
            if k:C[k]=max(C.get(k,0),len(x))
        if s>0:print('P=(%g,%.3f)'%(x2/2,j*math.sqrt(3)/2),sorted(d),'at most',max(C.values()))
        for k,w in C.items():O.append((100+g,w,[d[t] for t in k]))
        for t,i in d.items():
            G=[set(T) for T in GOOD if not spoiled(R,t,T)]
            if G and not set.intersection(*G):
                for f,c in FAR.items():
                    if c is None:F.add((i,mp(f)))        # Lemma 15 (iv)
            for f,c in FAR.items():    # Lemma 15 (iii): far ends of the lines x=c/2
                if c is not None and any(len({abs(2*a-c) for a in T})==3 for T in G):F.add((i,mp(f)))
    for l in open(Ff):F.add(tuple(map(int,l.split()[1:])))
    with open(out+'.opt','w') as f:
        for a,w,e in O:f.write(f"O {a} {w} {len(e)} {' '.join(map(str,e))}\n")
        for x in sorted(F,key=lambda x:(len(x),x)):f.write(f"F {len(x)} {' '.join(map(str,x))}\n")
    print('options',len(O),'forbidden sets',len(F));print('Lemma 21: %d choices rejected, each checked in whole numbers; smallest margin %.2g'%(REJ,RMIN))
