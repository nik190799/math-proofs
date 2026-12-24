# R=7 radii, k=3 of them <=1/sqrt3, N=21 points of Y: exact check. Geometry in integers (unit 1/Q, outward rounding), logic by cadical.
# hand reduction: with S/L = small/large radii: (number of active points with two large radii) >= 4 + lost bonuses + sum C(mu,2)
import sys,itertools,time,json,os
from functools import lru_cache
from math import isqrt
import numpy as np
from pysat.solvers import Cadical153
Q=1<<24; Q2=Q*Q; S3lo=isqrt(Q2//3); S3hi=S3lo+1; M=8
MUT=os.environ.get('MUT','')
NEED=4 if MUT!='need' else 3
R=7;k=3
def sub(b):
    return [(b[0]+(b[1]-b[0])*i//M, b[0]-((-(b[1]-b[0])*(i+1))//M)) for i in range(M)]
@lru_cache(None)
def cells(bb,ba):    # bb: |pb| box, ba: |pa| box ; a=0,b=(1,0)
    o=[]
    for s in sub(bb):
        for r in sub(ba):
            if s[1]+r[1]<Q: continue
            x0=(r[0]**2-s[1]**2+Q2)//(2*Q); x1=-((-(r[1]**2-s[0]**2+Q2))//(2*Q))
            mx=max(abs(x0),abs(x1)); mn=0 if x0<=0<=x1 else min(abs(x0),abs(x1))
            hi=r[1]**2-mn*mn; lo=r[0]**2-mx*mx
            if hi<0: continue
            o.append((x0,x1,isqrt(lo) if lo>0 else 0,isqrt(hi)+1,s[0],s[1],r[0],r[1]))
    return np.array(o,dtype=np.int64).reshape(-1,8).T
@lru_cache(None)
def pair(same,p,q):   # returns (can |pq|=1, can |pq| be 1 or a radius of p or q, can |pq|<=1)
    P=cells(*p);U=cells(*q)
    if P.shape[1]==0 or U.shape[1]==0: return (False,)*3
    P=P[:,:,None];U=U[:,None,:]
    dx1=np.maximum(P[1]-U[0],U[1]-P[0]);dx0=np.maximum(0,np.maximum(P[0]-U[1],U[0]-P[1]))
    if same: dy1=np.maximum(P[3]-U[2],U[3]-P[2]);dy0=np.maximum(0,np.maximum(P[2]-U[3],U[2]-P[3]))
    else: dy1=P[3]+U[3];dy0=P[2]+U[2]
    d0=dx0*dx0+dy0*dy0;d1=dx1*dx1+dy1*dy1
    one=(d0<=Q2)&(d1>=Q2);hit=one.copy()
    for T in(P,U):
        for i in(4,6): hit|=(d0<=T[i+1]**2)&(d1>=T[i]**2)&(d0<=Q2)
    return bool(one.any()),bool(hit.any()),bool((d0<=Q2).any())
def bonus(s,r):
    s,r=s[0],r[0]
    if MUT=='allbonus': return True
    if 2*s<=Q: return s*s+r*r<=Q2
    return 2*r+isqrt(4*s*s-Q2)<=isqrt(3*Q2)+1
def sat(b,want=False):
    n=0;cl=[]
    def new():
        nonlocal n;n+=1;return n
    O=[(i,j) for i in range(R) for j in range(R) if i!=j and cells(b[i],b[j]).shape[1]]
    P=[(s,)+o for s in(0,1) for o in O]; x={p:new() for p in P};y={p:new() for p in P}
    def atmost(l,m):
        for c in itertools.combinations(l,m+1): cl.append([-v for v in c])
    def atleast(l,m):
        if len(l)<m: return False
        for c in itertools.combinations(l,len(l)-m+1): cl.append(list(c))
        return True
    for r in range(R):
        for i in(1,2):
            l=[x[p] for p in P if p[i]==r]
            if not atleast(l,3): return False
            atmost(l,3)
    loss=[];gain=[]
    sm=lambda p:(p[1]<k)+(p[2]<k)
    for p in P:
        cl.append([-y[p],x[p]])
        if sm(p)==0: gain.append(y[p]);continue
        bo=(p[1]<k and bonus(b[p[1]],b[p[2]]))+(p[2]<k and bonus(b[p[2]],b[p[1]]))
        # contribution: bo if not active, 1 if active; lost = sm - contribution
        if sm(p)==1:
            if bo==0: v=new();cl.append([-x[p],y[p],v]);loss.append(v)
        else:
            if bo<=1: v=new();cl.append([-x[p],v]);loss.append(v)
            else: v=new();cl.append([-y[p],v]);loss.append(v)
            if bo==0: v=new();cl.append([-x[p],y[p],v]);loss.append(v)
    for e in itertools.combinations(range(R),2):
        l=[x[p] for p in P if {p[1],p[2]}==set(e)]
        for t in(2,3,4):
            for _ in range(t-1):
                if len(l)<t: continue
                v=new();loss.append(v)
                for c in itertools.combinations(l,t): cl.append([-u for u in c]+[v])
    for p in P:
        for q in P:
            if p!=q and p[0]==q[0] and q[1]>=p[1] and q[2]>=p[2]: cl.append([-y[p],-x[q]])
    bx=lambda p:(b[p[1]],b[p[2]])
    nb={p:[] for p in P}
    for p,q in itertools.combinations(P,2):
        one,hit,le=pair(p[0]==q[0],bx(p),bx(q)); share=set(p[1:])&set(q[1:])
        if not le or (not share and not hit): cl.append([-x[p],-x[q]])
        if one and p[0]!=q[0]: nb[p].append(y[q]);nb[q].append(y[p])
    for p in P: cl.append([-y[p]]+nb[p])
    # counters: C[j] true if >= j losses ; G[j] true only if >= j gains.  gains<=8 (chains of length <=4 on each side)
    J=9
    def up(l):
        prev=[None]*(J+1)
        for v in l:
            cur=[None]+[new() for _ in range(J)]
            for j in range(1,J+1):
                if prev[j]: cl.append([-prev[j],cur[j]])
                if j==1: cl.append([-v,cur[1]])
                elif prev[j-1]: cl.append([-v,-prev[j-1],cur[j]])
            prev=cur
        return prev
    def down(l):
        prev=[None]*(J+1)
        for v in l:
            cur=[None]+[new() for _ in range(J)]
            for j in range(1,J+1):
                a=[prev[j]] if prev[j] else []
                cl.append([-cur[j],v]+a)
                if j>1: cl.append([-cur[j]]+([prev[j-1]] if prev[j-1] else [])+a)
            prev=cur
        return prev
    C=up(loss);G=down(gain)
    if G[1] is None: return False
    cl.append([G[NEED]])
    for j in range(1,J+1):
        if NEED+j<=J: cl.append(([-C[j]] if C[j] else [])+[G[NEED+j]]) if C[j] else None
        elif C[j]: cl.append([-C[j]])
    with Cadical153(bootstrap_with=cl) as s:
        r=s.solve()
        if r and want: m=set(v for v in s.get_model() if v>0); return [(p,y[p] in m) for p in P if x[p] in m]
        return r
if __name__=='__main__':
    f=sys.argv[1];lim=float(sys.argv[2]);t0=time.time()
    if os.path.exists(f): d=json.load(open(f));st=[tuple(map(tuple,b)) for b in d['st']];n=d['n'];dead=d['dead'];T=d['T'];mw=d['mw']
    else: st=[((0,S3hi),)*3+((S3lo,Q),)*4];n=dead=0;T=0;mw=Q
    last=t0
    while st and time.time()-t0<lim:
        b=st.pop();n+=1
        if not sat(b): dead+=1
        else:
            i=max(range(R),key=lambda i:b[i][1]-b[i][0]);lo,hi=b[i];mw=min(mw,hi-lo)
            if hi-lo<Q//2000: print('STUCK',[(u/Q,v/Q) for u,v in b],sat(b,True));sys.exit()
            m=(lo+hi)//2
            for h in((lo,m),(m,hi)):
                c=b[:i]+(h,)+b[i+1:]
                if all(c[j][0]<=c[j+1][1] for j in range(R-1)) and all(c[a][0]<=c[e][1] for a,e in itertools.combinations(range(R),2)): st.append(c)
        if time.time()-last>30:last=time.time();print(round(last-t0),'n',n,'dead',dead,'stack',len(st),'minw',mw/Q,flush=True)
    json.dump(dict(st=st,n=n,dead=dead,T=T+time.time()-t0,mw=mw),open(f,'w'))
    print('nodes',n,'dead',dead,'left',len(st),'minw',mw/Q,'sec',round(T+time.time()-t0),'CLOSED' if not st else 'OPEN')
