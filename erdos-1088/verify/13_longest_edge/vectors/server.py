# server.py: answers the questions of edge_search.cpp (rule VECTOR).  Lines "n x y e ..." = a set found by the search; "v R k x y c ..." = one size vector (radius, centres, counts).
# Answer: "m  R k x y v ..." = m refuted vectors (Lemma 61), reduced as long as they stay refuted.  Limits VBUD (conflicts) and VTL (seconds): no answer means not refuted.
import sys,math,time,random,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cores import solve2,S178
from larger import solve3
def D0(m): return max(dist(m,(0,0)),dist(m,(1,0)))-1e-7
def iso(m,R): return 45*R<D0(m)
def capR(m,R): return 5 if R<1/90 or 17*R<D0(m) else 6 if 9*R<D0(m) else 7 if 3*R<D0(m) else 99
from math import dist
RS=[.0108,.005,.002,.0008]; PLANT=os.environ.get('VPLANT'); BUD=int(os.environ.get('VBUD','40000')); TL=float(os.environ.get('VTL','20'))
LOG=open(os.environ.get('VLOG',os.devnull),'a'); MEMO={}; rnd=random.Random(5)
def ref(M,R,v,bud=BUD,tl=TL): # (False, smaller vector) refuted / (True,None) / (None,None)
    k=(R,)+tuple((m,c) for m,c in zip(M,v) if c)
    if k in MEMO: 
        r=MEMO[k]
        if r[0] is False: return False,[r[1].get(m,0) for m in M]
        if r[0] or r[2]>=bud: return r[0],None
    I=[i for i,c in enumerate(v) if c]; P=[M[i] for i in I]; u=[v[i] for i in I]; r=None
    if any(c>capR(p,R) for c,p in zip(u,P)): j=[c>capR(p,R) for c,p in zip(u,P)].index(True); r=(False,[(capR(P[j],R)+1)*(i==j) for i in range(len(u))])
    elif max(u)>=5 and sum(c>=4 for c in u)>1:
      for i in [i for i,c in enumerate(u) if c>=5 and iso(P[i],R)]:
        for j,c in enumerate(u):
            if c>=4 and j!=i and 2*R/dist(P[i],P[j])<=S178 and r is None: r=(False,[5 if h==i else 4 if h==j else 0 for h in range(len(u))])
    if r is None: r=solve2(P,R,u,(),bud,tl) if R<1/90 else solve3(P,[R]*len(P),u,[iso(p,R) for p in P],(),bud,tl)
    MEMO[k]=(r[0],dict(zip(P,r[1])) if r[1] else None,bud)
    if r[0] is False:
        w=[0]*len(M)
        for i,c in zip(I,r[1]): w[i]=c
        return False,w
    return r[0],None
def reduce(M,R,u,order):
    u=list(u)
    for i in order:
        while u[i]>0:
            w=u[:]; w[i]-=1
            if not any(w): break
            r=ref(M,R,w,1500,1.5)
            if r[0] is False: u=r[1]
            else: break
    return u
def places(pt,R):
    M=[];v=[]
    for x,y,e in pt:
        for i,m in enumerate(M):
            if dist(m,(x,y))+e<R*.98: v[i]+=1; break
        else:
            c=(round(x,4),round(y,4)) if R>=.002 else (round(x,5),round(y,5))
            if dist(c,(x,y))+e>=R*.98 or any(dist(c,m)<=2.05*R for m in M): return None
            M.append(c); v.append(1)
    return M,v
def cores(M,R,u):
    ix=list(range(len(u))); return sorted({tuple(reduce(M,R,u,o)) for o in (sorted(ix,key=lambda i:u[i]),sorted(ix,key=lambda i:-u[i]))})
def out(L): print(len(L),*[' '.join([repr(R),str(sum(c>0 for c in u))]+['%r %r %d'%(m[0],m[1],c) for m,c in zip(M,u) if c]) for R,M,u in L],end='')
for line in sys.stdin:
    t0=time.time(); f=line.split()
    if f[0]=='v':
        R=float(f[1]); k=int(f[2]); M=[(float(f[3+3*i])+0.,float(f[4+3*i])+0.) for i in range(k)]; v=[int(f[5+3*i]) for i in range(k)]
        r=(False,v) if PLANT else ref(M,R,v); us=[]
        if r[0] is False: us=[v] if PLANT else cores(M,R,r[1])
        out([(R,M,u) for u in us]); print(flush=True)
        print('V %.2f'%(time.time()-t0),R,r[0],list(zip(M,v)),us,file=LOG,flush=True); continue
    n=abs(int(f[0]))
    if f[0][0]=='-': print(0,flush=True); continue
    pt=[tuple(map(float,f[1+3*i:4+3*i])) for i in range(n)]; L=[]; st=[]
    for R in RS:
        q=places(pt,R)
        if q is None: st.append((R,'places')); continue
        M,v=q; r=(False,v) if PLANT else ref(M,R,v); st.append((R,r[0],[(m,c) for m,c in zip(M,v)]))
        if r[0] is False: L=[(R,M,u) for u in ([v] if PLANT else cores(M,R,r[1]))]; break
    out(L); print(' 0',flush=True)
    print('S %.2f'%(time.time()-t0),st,[u for _,_,u in L],file=LOG,flush=True)
