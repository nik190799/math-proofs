# family A at every special t (pair-special 321 roots, triple-special 16 roots, special t of the 8-set of 60-degree points): 50 digits, tol 1e-20 (adds only).
# largest set W of V(t) such that every 4-set of W+P with at least two points in W repeats a distance.
import re,sys,pickle,itertools as I
src=open('famA_sym.py').read(); src=src[:src.index("print('triples of names")]; exec(src)
import mpmath as mp, math; mp.mp.dps=50; TOL=mp.mpf(10)**-20
from collections import Counter
def V(P):
    out=[]; trip=list(I.combinations(range(4),3)); A=[]
    for T in trip:
        s=[('b',(P[i]+P[j])/2,None) for i,j in I.combinations(T,2)]+[('c',P[i],(P[j]-P[k])**2) for i in T for j,k in I.combinations(T,2)]
        A.append(s)
    Af=[[(c[0],float(c[1]),None if c[2] is None else float(c[2])) for c in s] for s in A]
    def on(c,z,e): return abs(z[0]-c[1])<e if c[0]=='b' else abs((z[0]-c[1])**2+z[1]**2-c[2])<e
    for x,y in I.combinations(range(4),2):
        for a in A[x]:
            for b in A[y]:
                if a[0]=='b' and b[0]=='b': continue
                if b[0]=='b': a_,b_=b,a
                else: a_,b_=a,b
                if a_[0]=='b': u=a_[1]; H=b_[2]-(u-b_[1])**2
                else:
                    if abs(a_[1]-b_[1])<TOL: continue
                    u=((a_[1]**2-a_[2])-(b_[1]**2-b_[2]))/(2*(a_[1]-b_[1])); H=a_[2]-(u-a_[1])**2
                if H<TOL or abs(u)<TOL: continue
                z=(u,mp.sqrt(H)); zf=(float(u),float(z[1]))
                if not all(any(on(c,zf,1e-7) for c in s) for s in Af): continue
                if not all(any(on(c,z,TOL) for c in s) for s in A): continue
                if any(abs(z[0]-w[0])+abs(z[1]-w[1])<mp.mpf(10)**-12 for w in out): continue
                out+= [z,(z[0],-z[1])]
    return out
mindiff=[1.0]
def best(P,W):
    pts=[(p,mp.mpf(0)) for p in P]+W; N=len(pts); D={}; Df={}
    for i,j in I.combinations(range(N),2): D[i,j]=(pts[i][0]-pts[j][0])**2+(pts[i][1]-pts[j][1])**2; Df[i,j]=float(D[i,j])
    memo={}
    def rep(*q):
        q=tuple(sorted(q))
        if q not in memo:
            e=list(I.combinations(q,2)); r=False
            for a,b in I.combinations(e,2):
                if abs(Df[a]-Df[b])<1e-8:
                    d=abs(D[a]-D[b])
                    if d<TOL: r=True; break
                    mindiff[0]=min(mindiff[0],float(d))
            memo[q]=r
        return memo[q]
    adj={i:set() for i in range(4,N)}
    for i,j in I.combinations(range(4,N),2):
        if all(rep(p,q,i,j) for p,q in I.combinations(range(4),2)): adj[i].add(j); adj[j].add(i)
    B=[]
    def rec(cur,cand):
        nonlocal B
        if len(cur)>len(B): B=cur
        for k,x in enumerate(cand):
            if len(cur)+len(cand)-k<=len(B): return
            rec(cur+[x],[y for y in cand[k+1:] if y in adj[x] and all(rep(x,y,c,p) for c in cur for p in range(4)) and all(rep(x,y,c,d) for c,d in I.combinations(cur,2))])
    rec([],list(range(4,N))); return len(B),[tuple(round(float(v),4) for v in pts[i]) for i in B]
R={}
for k in list(spec)+list(ROOT)+PAIRK if 'PAIRK' in globals() else list(fobj):
    for r in RR(fobj[k]): R[r.str(45,radius=False)]=k
mode=sys.argv[1]
if mode=='special':
    H=Counter(); top=[]
    for s,k in R.items():
        t=mp.mpf(s)
        if abs(t-mp.mpf(1)/3)<1e-9: continue
        P=[-1,-t,t,1]; W=V([mp.mpf(x) for x in P]); b=best([mp.mpf(x) for x in P],W); H[b[0]]+=1; top.append((b[0],round(float(t),6),k,b[1]))
    top.sort(key=lambda x:-x[0]); print('special t',len(R),'histogram',dict(H),'smallest nonzero difference below 1e-8:',mindiff[0]); [print('  ',x) for x in top[:6]]
else: # the 8-set (+-a,+-sqrt3 b),(+-b,+-sqrt3 a), a=(1+t)/2,b=(1-t)/2: squared distances are polynomials in t of degree 2; exact special t
    from fractions import Fraction as Fr
    T=Z([0,1]); a2,b2=1+T,1-T   # doubled
    S=[(sx*u,sy*v) for u,v in((a2,b2),(b2,a2)) for sx in(1,-1) for sy in(1,-1)]
    def dist(i,j):
        if i<4 and j<4: return 4*(P[i]-P[j])**2
        if i<4: return (S[j-4][0]-2*P[i])**2+3*S[j-4][1]**2
        return (S[i-4][0]-S[j-4][0])**2+3*(S[i-4][1]-S[j-4][1])**2
    DD={(i,j):dist(i,j) for i,j in I.combinations(range(12),2)}
    sp={}
    for x,y in I.combinations(DD.values(),2):
        if x-y!=0:
            for f,_ in (x-y).factor()[1]:
                if f.degree()>0:
                    for r in realroots(f): sp[str(f)]=f
    def bestE(eq):
        rep=lambda *q:(lambda e:any(eq(DD[x],DD[y]) for x,y in I.combinations(e,2)))(list(I.combinations(sorted(q),2)))
        m=0
        for mask in range(1<<8):
            W=[4+i for i in range(8) if mask>>i&1]
            if len(W)<=m: continue
            if all(rep(p,q,i,j) for i,j in I.combinations(W,2) for p,q in I.combinations(range(4),2)) and all(rep(p,*w) for w in I.combinations(W,3) for p in range(4)) and all(rep(*w) for w in I.combinations(W,4)): m=len(W)
        return m
    print('60-degree set: generic',bestE(lambda x,y:x==y),'special t',{k:bestE(lambda x,y:(x-y)%f==0) for k,f in sp.items() if k!='3*x + (-1)'})
