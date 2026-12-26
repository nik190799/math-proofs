# Certificate for four points on a short arc, shapes without a rigid ratio.  usage: driver.py WORKDIR [chart numbers]
# Targets for the number of points of K: 8 in (sym), 10 in (in) and (out).
# WORKDIR holds the compiled programs cert (intervals) and cert_fp (finite field); names?.txt (copied there) and charts.json are read from the folder of this program.
# For every chart: (1) orders of vanishing on the edges: interval run (certified nonzero coefficient => true order <= v) and the same formulas in
# F_{p^2} at a point, for one fixed prime (this only produces the tables; they are checked by orders/run_orders.py, Appendix A); (2) the box certificate.
# Every table must have the sha256 listed in orders/stored_tables.sha256, the list to which the randomised verification applies; otherwise the chart fails.
# HAVE=1: tables that are already in WORKDIR are used (after the same comparison).  DROP=1: the table of a chart is deleted after its certificate,
# except those of the charts 21, 68, 69, 103, 105, 107 (used by on_edges/curves.py); without DROP=1 all tables stay (about 1.9 GB), for edges_check.py and orders/run_orders.py.
# Charts 103 to 106: the certificate gets a copy of the table in which all orders of the four names of LOWER are 0 on both edges (edges_check.py does not decide the sign of
# their discriminants at the corner U = T = 0). An order that is too small can only add edges and names, so this is safe, and (E') is not needed for these names.
# Charts 6, 11, 14, 112: boxes in a strip near a curve are left to the charts 103 to 112 (EXC, function strip of certificate.cpp); strips.py proves that these charts cover the strips.
import sys,os,subprocess,shutil,numpy as np,time,copy,json,hashlib
from fractions import Fraction as Fr
from concurrent.futures import ThreadPoolExecutor
W=os.path.abspath(sys.argv[1]); OUT=W; ONLY=[int(x) for x in sys.argv[2:]]; KS,KA=8,10; TO=os.environ.get('CTO','600'); NP=int(os.environ.get('NP','1'))
HERE=os.path.dirname(os.path.abspath(__file__))
for f in range(3): shutil.copy(os.path.join(HERE,'names%d.txt'%f),W)   # the programs read the name lists from the work folder
J=json.load(open(os.path.join(HERE,'charts.json')))   # name, family, t0, sign, range of U, range of T, first subdivision, chart options
SHA=dict(reversed(l.split()) for l in open(os.path.join(HERE,'orders','stored_tables.sha256')))
def load(fn):
    b=np.fromfile(fn,np.int8); p=0; R=[]
    for _ in 'LT':
        n=int(b[p:p+4].copy().view(np.int32)[0]); p+=4
        if n==0: R.append(None); continue
        o=[]
        for m,sh in((n,(n//2,2)),(n,(n//2,2)),(32,(16,2)),(n*n*130,(n,n,130)),(n*32,(n,32))): o.append(b[p:p+m].reshape(sh).astype(int)); p+=m
        R.append(o)
    assert p==len(b); return R
LOWER={103:[44,50,52,58],104:[44,50,52,58],105:[45,51,53,59],106:[45,51,53,59]}
def lowered(k):
    b=bytearray(open('%s/tab_%d'%(W,k),'rb').read()); p=0
    for _ in 'UT':
        n=int(np.frombuffer(bytes(b[p:p+4]),np.int32)[0]); p+=4
        if n==0: continue
        rows=[2*x+s for x in LOWER[k] for s in (0,1)]
        for r in rows: b[p+r]=0                      # discriminants
        p+=n+n+32; q=p+n*n*130
        f=np.frombuffer(bytes(b[p:q]),np.int8).reshape(n,n,130).copy(); t=np.frombuffer(bytes(b[q:q+n*32]),np.int8).reshape(n,32).copy()
        f[rows]=0; f[:,rows]=0; t[rows]=0; b[p:q]=f.tobytes(); b[q:q+n*32]=t.tobytes(); p=q+n*32
    assert p==len(b); open('%s/low_%d'%(W,k),'wb').write(bytes(b)); return '%s/low_%d'%(W,k)
s6=[2,3,0,1,4,5,7,6,8,11,12,9,10]; s4=[0,2,1,3,4,6,5,10,12,11,7,9,8]   # swap z<->z' on the 13 equalities
for P in (s6,s4): assert sorted(P)==list(range(13)) and all(P[P[i]]==i for i in range(13))
SW=np.array([13*g+(s6 if g<6 else s4)[i] for g in range(10) for i in range(13)])
def final(A,B):
    """keep interval order v where the orbit (sign flips of the roots) has the same pattern and the same sum as mod p; else min of the mod p orbit."""
    A=copy.deepcopy(A); msg=[]
    for E,a,b in zip('UT',A,B):
        if a is None:
            if b is not None: raise Exception('table missing in interval run')
            continue
        if b is None: raise Exception('table missing in mod p run')
        bad=[int((x>y).sum()) for x,y in zip(a[:3],b[:3])]
        if bad!=[0,0,0]: raise Exception('disc/num/D interval order > mod p order %s'%bad)
        N=a[0].shape[0]*2; r=np.arange(N)^1
        def cmp(va,vb,sym):
            orb=[(va[s],vb[s]) for s in sym]
            pat=np.all([(x[0]<0)==(x[1]<0) for x in orb],axis=0); sm=sum(x[0] for x in orb)==sum(x[1] for x in orb)
            ok=(pat&sm)|np.all([x[0]<=0 for x in orb],axis=0)
            lb=np.maximum(0,np.min([x[1] for x in orb],axis=0)); bb=~ok&(va>0); va[bb]=np.minimum(va,lb)[bb]; return int((~ok).sum())
        iu=np.triu(np.ones((N,N),bool),1); fa,fb=a[3],b[3]; S=[(slice(None),slice(None)),(r,slice(None)),(slice(None),r),(np.ix_(r,r))]
        same=(np.arange(N)[:,None]//2==np.arange(N)[None,:]//2); d=iu&same
        # pairs of the two names of one pair of circles: the mod p run may have the two names in the other order, which maps equality e to SW[e].
        # The interval order v is kept only if v(e)+v(SW e) = m(e)+m(SW e) with both v >= 0 (then v = true order whatever the order of the names);
        # otherwise min(v, m(e), m(SW e)), at least 0. This does not depend on how the names are matched.
        own=fa.copy(); own[~d]=0; bo=(fa>0)&d[:,:,None]&((fa+fa[:,:,SW]!=fb+fb[:,:,SW])|(fa[:,:,SW]<0)); own[bo]=np.minimum(fa,np.maximum(0,np.minimum(fb,fb[:,:,SW])))[bo]
        bo=bo&(own<fa)
        fa2,fb2=fa.copy(),fb.copy(); fa2[~iu|same]=0; fb2[~iu|same]=0
        c=cmp(fa2,fb2,S); t=cmp(a[4],b[4],[slice(None),r]); a[3][:]=np.where(d[:,:,None],own,fa2)
        msg.append('%s: own-pair repl %d, pair repl %d, third repl %d'%(E,int(bo.sum()),c,t))
    return A,'; '.join(msg)
def env_of(e,**x): return {**os.environ,**{a:str(v) for a,v in e.items()},**{a:str(v) for a,v in x.items()}}
def orders(k):
    if os.environ.get('HAVE') and os.path.exists('%s/tab_%d'%(W,k)): return k,True,'table from an earlier run'
    name,f,te,sg,L,T,n,e=J[k]; arg=lambda b:[str(v) for v in [W+'/'+b,f,te,sg,1,L[0],L[1],T[0],T[1],14,1e-5,1,1]]
    try:
        r=subprocess.run(arg('cert'),cwd=W,env=env_of(e,DUMP='%s/d%d_i'%(W,k),IDS='%s/ids%d_i'%(W,k)),capture_output=True,text=True,timeout=600)
        if r.returncode: return k,False,'interval table run failed '+r.stderr[-100:]
        A=load('%s/d%d_i'%(W,k)); Ii=open('%s/ids%d_i'%(W,k)).read().split('\n')
        res=[]
        for ps,seed in ((0,5),):
            r=subprocess.run(arg('cert_fp'),cwd=W,env=env_of(e,DUMP='%s/d%d_p%d'%(W,k,ps),FPRUN=1,PS=ps,RSEED=seed),capture_output=True,text=True,timeout=600)
            if r.returncode: return k,False,'mod p run failed %s %s'%(r.stdout[-60:],r.stderr[-60:])
            B=load('%s/d%d_p%d'%(W,k,ps)); res.append(final(A,B))
        T1,T2=res[0][0],res[0][0]
        for x,y in zip(T1,T2):
            if (x is None)!=(y is None) or (x is not None and any(not np.array_equal(p,q) for p,q in zip(x,y))): return k,False,'MISMATCH between the two primes'
        with open('%s/tab_%d'%(W,k),'wb') as h:
            for a in T1:
                h.write(np.int32(0 if a is None else 2*a[0].shape[0]).tobytes())
                if a is not None: [h.write(x.astype(np.int8).tobytes()) for x in a]
        for x in ('d%d_i','ids%d_i','d%d_p0'):
            if os.path.exists('%s/%s'%(W,x%k)): os.remove('%s/%s'%(W,x%k))   # work files of this chart, no longer needed
        return k,True,'tables: U %s T %s | %s'%(A[0] is not None,A[1] is not None,res[0][1])
    except Exception as ex: return k,False,'EXC '+str(ex)[:100]
# Boxes left out near a curve (exact rationals, pi in [PL,PH]): does the box lie in the image of the charts that cover the strip?  The chart maps are those of strips.py.
PL,PH=Fr(314159265358979,10**14),Fr(314159265358980,10**14); fr=lambda v:Fr(str(v)); RU=lambda k,i:fr(J[k][4][i]); RT=lambda k,i:fr(J[k][5][i])
def in11(u0,u1,t0,t1):                               # 103, 104: x/d = (2pi/3)/(1-d) +- U^2;  105, 106: x/d = -(2pi/3)/(1+d) +- U^2;  d = T^2
    if t1>min(RT(k,1) for k in (103,104,105,106)): return False
    d0,d1=t0*t0,t1*t1; m=min(RU(k,1) for k in (103,104,105,106))**2
    return any(u1-lo<=m and hi-u0<=m for lo,hi in ((2*PL/3/(1-d0),2*PH/3/(1-d1)),(-2*PH/3/(1+d0),-2*PL/3/(1+d1))))
def in6(u0,u1,t0,t1):                                # x = U^2, a/x = pi T/2 - 1/3 - x T/2;  109: U = x, T = a/x^2;  110, 111: U = |a|/x, T = x^2/|a|
    x0,x1=u0*u0,u1*u1; lo,hi=PL*t0/2-Fr(1,3)-x1*t1/2,PH*t1/2-Fr(1,3)-x0*t0/2; B=min(-RT(109,0),RT(109,1))
    return max(abs(lo),abs(hi))<=min(RU(110,1),RU(111,1)) and x1<=RU(109,1) and 1/B<=min(RT(110,1),RT(111,1))
def in14(l0,l1,t0,t1): return t0>0 and max(abs(l0-PH/3),abs(l1-PL/3))<=min(-RU(112,0),RU(112,1))*t0 and t1<=RT(112,1)**2     # x = dU, d = T^2
def in112(u0,u1,t0,t1):                              # 107, 108: x/d = (pi/6)/(1-d/2) +- U^2
    if t1>min(RT(107,1),RT(108,1)): return False
    d0,d1=t0*t0,t1*t1; m=min(RU(107,1),RU(108,1))**2; return u1-PL/6/(1-d0/2)<=m and PH/6/(1-d1/2)-u0<=m
STRIP={6:in6,11:in11,14:in14,112:in112}
def cert(k):
    name,f,te,sg,L,T,n,e=J[k]; t0=time.time()
    a=['timeout',TO,W+'/cert',f,te,sg,1,L[0],L[1],T[0],T[1],KS if f==0 else KA,1e-5,*n]
    r=subprocess.run([str(v) for v in a],cwd=W,env=env_of(e,TAB=lowered(k) if k in LOWER else '%s/tab_%d'%(W,k),ALLBAD=1,**({'EXC':k} if k in STRIP else {})),capture_output=True,text=True)
    o=[l for l in r.stdout.split('\n') if l.startswith('SUM')]; b=[l for l in r.stdout.split('\n') if l.startswith(' bad')][:4]
    ok=bool(o) and o[0].endswith('bad 0') and r.returncode==0
    if k in LOWER: os.remove('%s/low_%d'%(W,k))
    if o and not ok and r.returncode==0 and (e['CH']==7 or k in STRIP):
        # bad boxes inside a spot square |L-Ls|,|t-ts|<=.001 (covered by the spot charts 77-84) are allowed; checked in exact rationals
        SP=[(0,Fr(1,5),5,6),(2,Fr(1,3),1,2),(0,Fr(1,3),1,2),(2,Fr(2,5),5,6),(0,Fr(1),1,3),(2,Fr(0),1,3)]; tq=Fr(1,3) if te=='1/3' else Fr(str(te))
        allb=[l for l in r.stdout.split('\n') if l.startswith(' bad')]; inside=cur=0
        for l in allb:
            v=[Fr(x) for x in l.replace(' bad L[','').replace('] T[',',').split(']')[0].split(',')]
            ts=sorted([tq+sg*v[2],tq+sg*v[3]])
            if k in STRIP and STRIP[k](*v): cur+=1
            elif e['CH']==7 and any(ff==f and v[0]>=a*PH/b-Fr(1,1000) and v[1]<=a*PL/b+Fr(1,1000) and ts[0]>=t0-Fr(1,1000) and ts[1]<=t0+Fr(1,1000) for ff,t0,a,b in SP): inside+=1
        if inside+cur==len(allb) and o[0].endswith('bad %d'%len(allb)): ok=True; b=['%d bad boxes: %d in spot squares, %d in the strip of a curve'%(len(allb),inside,cur)]
    if o and not ok and r.returncode==0 and k==77:
        # boxes on the curve L(1-t)/2 = pi/3 (chord p1p2 = radius) are covered by chart 99 (at L=5pi/6, t=1/5); exact rationals.
        # a = L(1-t)/2 - pi/3.  Chart 77 (x=L-5pi/6=U, t=1/5+xT): a/x = 2/5 - 5 pi T/12 - xT/2.  99: x=U^2<=9e-4, |a/x|<=.0099.
        allb=[l for l in r.stdout.split('\n') if l.startswith(' bad')]; inside=0; mx=0
        for l in allb:
            u0,u1,v0,v1=[Fr(x) for x in l.replace(' bad L[','').replace('] T[',',').split(']')[0].split(',')]; assert u0>=0 and v0>0
            x1=u1; lo,hi=Fr(2,5)-5*PH*v1/12-x1*v1/2,Fr(2,5)-5*PL*v0/12; lim=(Fr(9,10000),Fr(99,10000))
            m=max(abs(lo),abs(hi)); mx=max(mx,m); inside+=(x1<=lim[0] and m<=lim[1])
        if inside==len(allb) and o[0].endswith('bad %d'%len(allb)): ok=True; b=['%d bad boxes, all in the region of chart 99 (max |a/x| %.2e)'%(inside,float(mx))]
    return k,ok,'%s %.0fs %s'%(o[0] if o else 'NOT FINISHED (timeout/crash rc=%d) %s'%(r.returncode,r.stderr[-80:]),time.time()-t0,' | '.join(b))
def one(k):
    k,ok,m=orders(k); r=(False,'not run (orders failed)'); tab='%s/tab_%d'%(W,k)
    if ok and hashlib.sha256(open(tab,'rb').read()).hexdigest()!=SHA['tab_%d'%k]: ok,m=False,'TABLE DIFFERS from orders/stored_tables.sha256'
    if ok: r=cert(k)[1:]
    if os.environ.get('DROP') and k not in (21,68,69,103,105,107) and os.path.exists(tab): os.remove(tab)
    return k,ok,m,r
idx=ONLY or list(range(len(J)))
t0=time.time(); OK={}; R={}; M={}; CF=os.path.join(OUT,'cert_%d_%d.txt'%(KS,KA))
def line(k): return '%d %s %s\n'%(k,'CLOSED' if R[k][0] else 'OPEN',R[k][1])
with open(CF,'w') as h, ThreadPoolExecutor(NP) as x:
    for k,ok,m,r in x.map(one,idx): OK[k]=ok; M[k]=m; R[k]=r; h.write(line(k)); h.flush()
idx=sorted(idx)
open(CF,'w').write(''.join(line(k) for k in idx))
open(os.path.join(OUT,'orders.txt'),'w').write(''.join('%d %s %s %s\n'%(k,'OK' if OK[k] else 'FAIL',J[k][0],M[k]) for k in idx))
print('tables with the recorded sha256: %d of %d'%(sum(OK.values()),len(idx)))
print('%-4s %-36s %-4s %-14s %-10s %s'%('#','chart','fam','te,sg','orders','certificate (K=%d sym, %d in/out)'%(KS,KA)))
nb=0
for k in idx:
    name,f,te,sg,L,T,n,e=J[k]; ok,m=R[k]; nb+=not ok
    print('%-4d %-36s %-4d %-14s %-10s %s'%(k,name[:36],f,'%s,%s'%(te,sg),'ok' if OK[k] else 'FAIL',('closed'+(' |'+m.split('|')[-1] if '|' in m else ', bad 0') if ok else 'NOT CLOSED: ')+('' if ok else m[:150])))
print('TOTAL %d charts, NOT CLOSED %d, time %.0fs'%(len(idx),nb,time.time()-t0))
sys.exit(1 if nb else 0)
