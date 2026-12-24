"""Checks for exact-values.md. Python 3 and g++ (with OpenMP); python3 check.py   (last line: ALL CHECKS PASSED)
1. Theorem A for 2 <= b <= 266, in exact integers.
2. Theorem C: every certificate in certs/, in integer arithmetic. The certificates give weights and multipliers; everything they claim is recomputed here."""
import sys,json,itertools,subprocess,os,time,gzip,glob,tempfile
from math import comb
from multiprocessing import Pool
import exact as X
HERE=os.path.dirname(os.path.abspath(__file__)); DP=os.path.join(tempfile.mkdtemp(),"dp")
class Bad(Exception): pass
def need(c,msg):
    if not c: raise Bad(msg)
def tri_job(a):
    b,M,N,tr,X3,good,bad=a       # every x-point must lie in a certified box or in an "allowed" box
    for box,(c,lam,mu) in good:
        if not X.w3(tr,box,b,M,N,c,lam,mu): return False
    inb=lambda p,B:all(B[k][0]<=p[k]<=B[k][1] for k in range(3))
    B=[g[0] for g in good]+bad
    return all(any(inb(p,q) for q in B) for p in itertools.product(*X3))
def k4_job(a):
    b,M,N,q,rng,(c,lam,mu)=a; return X.w4(q,rng,b,M,N,c,lam,mu)
def combreq(b,M,N,D,r,Mp,rho0):
    if N-r>3: return rho0
    for rho in range(rho0,D*(N-r)+1):
        s=X.small(N-r,b,D,rho)
        if s is not None and s<=Mp: return rho
    return 10**9
SUB={}
def check(fn,pool,brute):
    t0=time.time(); C=json.load((gzip.open if fn.endswith('gz') else open)(fn)); b,M,N=C['b'],C['M'],C['N']; T=[tuple(t) for t in C['types']]; K=len(T); S=set(T); need(len(S)==K,"dup types")
    # 1. vertex types
    w={(D,r):(a,t) for D,r,a,t in C['wt']}
    for D in range(1,M+1):
        for r in range(1,N):
            if (D,r) in S: continue
            need((D,r) in w,f"type {(D,r)} has no witness"); a,t=w[D,r]; need(a>=0 and t>=0 and X.w1(D,r,b,M,N,a,t),f"type witness {(D,r)}")
    # 2. edges
    xs={}; wp={(i,j):{q[0]:q[1:] for q in wit} for i,j,wit in C['wp']}
    for i in range(K):
        for j in range(i,K):
            L=C['xs'][i][j]; xs[i,j]=xs[j,i]=L
            for x in range(max(0,T[i][1]+T[j][1]-N),min(T[i][1],T[j][1])+1):
                if x in L: continue
                need(x in wp[i,j],"pair witness missing"); need(X.w2(T[i],T[j],x,b,M,N,*wp[i,j][x]),"pair witness wrong")
    # 3. triangles
    good={tuple(t):g for t,g in C['wtri']}; al={tuple(t):g for t,g in C['allowed']}; jobs=[]
    for t in itertools.combinations_with_replacement(range(K),3):
        X3=[xs[t[0],t[1]],xs[t[0],t[2]],xs[t[1],t[2]]]
        if not all(X3) or min(T[i][0] for i in t)<2: continue
        jobs.append((b,M,N,[T[i] for i in t],X3,good.get(t,[]),al.get(t,[])))
    need(all(pool.imap_unordered(tri_job,jobs,chunksize=8)),"triangle certificate")
    # 4. K4
    wk={tuple(q):c for q,c in C['wk4']}; a4={tuple(q) for q in C['allowed4']}; j4=[]
    cand={tuple(sorted(t+(u,))) for t in al for u in range(K)}
    for q in cand:
        if min(T[i][0] for i in q)<3 or not all(q[:i]+q[i+1:] in al for i in range(4)) or q in a4: continue
        need(q in wk,"K4 witness missing"); j4.append((b,M,N,[T[i] for i in q],[(xs[q[i],q[j]][0],xs[q[i],q[j]][-1]) for i,j in X.PR4],wk[q]))
    need(all(pool.imap_unordered(k4_job,j4)),"K4 certificate")
    kf=[0 if any(i in q for q in a4) else 1 for i in range(K)]
    # 5. residual jams; 'sub': type index -> M0 such that no jam (M0,N-r) with members of size b-D exists (own certificate, or Theorem 1)
    sub={int(i):v for i,v in C.get('sub',{}).items()}
    for i,m0 in sub.items():
        q=(b-T[i][0],m0,N-T[i][1]); need(q[0]>=1 and q[2]>=1 and m0<q[0]*(q[0]+1)//2,"sub range")
        if q[2]**q[1]<2**(q[0]**2) or q in SUB: continue
        need(check(os.path.join(os.path.dirname(os.path.abspath(fn)).removesuffix('/sub'),'sub','cert_%d_%d_%d.json.gz'%q),pool,brute)==q,"sub certificate"); SUB[q]=1
    req=[]
    for i,(D,r) in enumerate(T):
        row=[]
        for Mp in range(M+1):
            rho,c=C['req'][i][Mp]; need(rho<0 or (c>0 and X.wB(D,r,Mp,rho,b,N,c)),"residual witness")
            q=combreq(b,M,N,D,r,Mp,max(rho+1,0)); row.append(q if q<=D*(N-r) and Mp>sub.get(i,-1) else 10**9)
        req.append(row)
    # 6. labels, Farkas vector
    inT=[set() for _ in range(K)]
    for (i,j,k),boxes in al.items():
        for r12,r13,r23 in boxes:
            for p,q,R in ((i,j,r12),(j,i,r12),(i,k,r13),(k,i,r13),(j,k,r23),(k,j,r23)): inT[p].update((q,x) for x in range(R[0],R[1]+1))
    lab=[[(u,x,T[u][1]-x,int((u,x) in inT[a])) for u in range(K) for x in xs[a,u]] for a in range(K)]
    y0,y1,yy=C['y']; Y={}
    for i,j,x,v in yy: need(i<j,"y index"); Y[i,j,x]=v; Y[j,i,x]=-v
    val=2*M*y0+b*N*y1; need(val>0 and all(isinstance(v,int) for v in [y0,y1]+list(Y.values())),"Farkas value")
    s=[f"{M} {K}"]+[f"{T[i][0]} {T[i][1]} {kf[i]}" for i in range(K)]+[" ".join(map(str,r)) for r in req]+[f"{y0} {y1}"]
    for a in range(K):
        s.append(str(len(lab[a]))); s+=[f"{u} {inc} {t} {Y.get((a,u,x),0)}" for u,x,inc,t in lab[a]]
    out=subprocess.run([DP],input="\n".join(s)+"\n0\n",capture_output=True,text=True,check=True).stdout.split("\n")
    mx=max([int(l.split()[2]) for l in out if l],default=None); need(mx is None or mx<=0,"a column violates the Farkas vector")
    # 7. optional second implementation: plain enumeration of every neighbour multiset
    n=sum(comb(len(lab[a])+T[a][0]-1,T[a][0]) for a in range(K)); br="not run"
    if n<=brute:
        cnt=ok=0; mb=None
        for a,(D,r) in enumerate(T):
            for nb in itertools.combinations_with_replacement(lab[a],D):
                cnt+=1; tn=[T[l[0]][0] for l in nb if l[3]]; m=len(tn); sv=sum(T[l[0]][0] for l in nb)
                t=min(m*(m-1)//2,sum(min(m-1,d-1) for d in tn)//2)
                if kf[a] and m>=3: t=m*m//4
                Mp=min(M,M-sv+t)
                if Mp<0 or sum(l[2] for l in nb)<req[a][Mp]: continue
                ok+=1; v=y0*D+y1*r+sum(Y.get((a,l[0],l[1]),0) for l in nb); mb=v if mb is None else max(mb,v); need(v<=0,"brute column")
        need(mb==mx,f"brute max {mb} differs from DP max {mx}"); br=f"agrees ({cnt} multisets, {ok} admissible)"
    print(f"b={b} (M,N)=({M},{N}) VERIFIED: types {K}, triples {len(jobs)} (allowed {len(al)}), K4 cert {len(j4)}, column max {mx}, Farkas value {val}, brute enumeration {br}, {time.time()-t0:.1f}s",flush=True)
    return b,M,N
def upper(b): return min(2**k+sum(((b+i)//k)**2 for i in range(k)) for k in range(1,b+1))
def lower(b,U):                      # min over M of M + least N with N^M >= 2^(b^2), or U if that is larger
    best,T=U,1<<(b*b)
    for M in range(1,U):
        lo,hi=1,best-M
        if hi<=1 or (hi-1)**M<T: continue
        while lo<hi:
            mid=(lo+hi)//2
            if mid**M>=T: hi=mid
            else: lo=mid+1
        best=min(best,M+lo)
    return best
VALUES={5:17,11:47,14:66,15:73,21:121,22:130,23:139,26:168,37:293,40:332,43:373,64:714}
if __name__=="__main__":
    equal=[]
    for b in range(2,267):           # U-L <= U/(6 log2 b)  <=>  b^(6(U-L)) <= 2^U
        U=upper(b); L=lower(b,U); assert b**(6*(U-L))<=1<<U,b
        if U==L: equal.append(b)
    print("Theorem A holds for 2 <= b <= 266; U = L for b =",equal,flush=True)
    subprocess.run(["g++","-O3","-fopenmp",os.path.join(HERE,"dp.cpp"),"-o",DP],check=True)
    done={}
    with Pool(2) as pool:
        for f in sorted(glob.glob(os.path.join(HERE,"certs","*.json.gz"))):
            b,M,N=check(f,pool,300000); done.setdefault(b,set()).add((M,N))      # raises Bad if anything fails
    for b,v in VALUES.items():
        U=upper(b); tot=U-1; assert U==v and b*(b+1)//2+2>tot
        left=[(M,tot-M) for M in range(1,tot-1) if (tot-M)**M>=2**(b*b) and (M,tot-M) not in done[b]]
        assert not left,(b,left); print(f"n(2,{b}) = {U}: all {len(done[b])} remaining pairs excluded")
    print("ALL CHECKS PASSED")
