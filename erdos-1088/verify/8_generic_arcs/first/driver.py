# Certificate for four points on a short arc, shapes without a rigid ratio.  usage: driver.py WORKDIR [chart numbers]
# Targets for the number of points of K: 7 in (sym), 9 in (in) and (out).
# WORKDIR holds the compiled programs cert (intervals) and cert_fp (finite field); names?.txt (copied there), charts.json (the charts) and plan.json (the runs) are read from the folder of this program.
# For every chart of plan.json: (1) orders of vanishing on the edges: interval run (certified nonzero coefficient => true order <= v) and the same formulas in
# F_{p^2} at a point, for one fixed prime (this only produces the tables; they are checked by orders/run_orders.py, Appendix A); (2) the box certificate.
# plan.json: for each chart a list of runs [region or null (= whole chart), 1 = with the table of orders, RW, MW, EU or null]; RW, MW: a box that is smaller than RW times the chart
# (or the region), or than MW, in both directions is not divided further but listed (if the chart is not closed then, it is computed again with RW times .05 and .0025). An empty list: only the table is made (charts 85, 96, 99, 109, which are not used in the covering).
# The charts 113 to 118 of charts.json are not used at all.
# A chart is reported as CLOSED if ledger.py finds, in rational arithmetic, that the rectangle of the chart is filled by the closed boxes, by boxes in a spot square or in another chart, and by strips left to other charts.
# The regions and all boxes that are not closed are written to WORKDIR/boxes/K.txt; ledger.py can be run on them again.
# Every table must have the sha256 listed in orders/stored_tables.sha256, the list to which the randomised verification applies; otherwise the chart fails.
# RESUME=1: charts with a result in WORKDIR/done are not computed again.  HAVE=1: tables that are already in WORKDIR are used (after the same comparison).  DROP=1: the table of a chart is deleted
# after its certificate, except those of the charts 68 and 69 (used by on_edges/curves.py); without DROP=1 all tables stay (about 2.4 GB), for edges_check.py and orders/run_orders.py.
# Charts 103 to 106: the certificate gets a copy of the table in which all orders of the four names of LOWER are 0 on both edges (edges_check.py does not decide the sign of
# their discriminants at the corner U = T = 0). An order that is too small can only add edges and names, so this is safe, and (E') is not needed for these names.
# Charts 135 to 137: two orders (LOWER2) are set from 3 to 2 in the table itself.
# (sym): boxes in strips near the curves |p1p2| = 1 and |p1p3| = 1 and near their special points are left to the charts 103 to 108 and 119 to 137 (STRIPS=1, EXC); strips_new.py and left_out.py prove that these cover them.
import sys,os,re,subprocess,shutil,numpy as np,time,copy,json,hashlib
from concurrent.futures import ThreadPoolExecutor
W=os.path.abspath(sys.argv[1]); OUT=W; ONLY=[int(x) for x in sys.argv[2:]]; KS,KA=7,9; TO=os.environ.get('CTO','3600'); NP=int(os.environ.get('NP','1'))
HERE=os.path.dirname(os.path.abspath(__file__))
for f in range(3): shutil.copy(os.path.join(HERE,'names%d.txt'%f),W)   # the programs read the name lists from the work folder
sys.path.insert(0,HERE); import ledger; os.makedirs(W+'/boxes',exist_ok=True); os.makedirs(W+'/done',exist_ok=True)
PLAN={int(k):v for k,v in json.load(open(os.path.join(HERE,'plan.json'))).items()}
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
LOWER2={135:('T',2,[(41,127,34),(59,83,34)]),136:('U',2,[(41,127,34),(59,83,34)]),137:('U',2,[(41,127,34),(59,83,34)])}   # edge, new order, entries (name, name, equality)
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
        T1=res[0][0]
        if k in LOWER2:
            ed,v,L_=LOWER2[k]; F=T1['UT'.index(ed)][3]
            for i,j,q in L_:
                for x in ((i,j,q),(j,i,int(SW[q]))): F[x]=min(F[x],v)
        with open('%s/tab_%d'%(W,k),'wb') as h:
            for a in T1:
                h.write(np.int32(0 if a is None else 2*a[0].shape[0]).tobytes())
                if a is not None: [h.write(x.astype(np.int8).tobytes()) for x in a]
        for x in ('d%d_i','ids%d_i','d%d_p0'):
            if os.path.exists('%s/%s'%(W,x%k)): os.remove('%s/%s'%(W,x%k))   # work files of this chart, no longer needed
        return k,True,'tables: U %s T %s | %s'%(A[0] is not None,A[1] is not None,res[0][1])
    except Exception as ex: return k,False,'EXC '+str(ex)[:100]
def cert(k):
    """A box that is smaller than RW is listed and must lie in a strip, a spot square or another chart; if one does not, the chart is computed again with a smaller RW."""
    for q in (1,.05,.0025):
        ok,m=cert1(k,q)
        if ok: break
    return ok,m+('' if q==1 else ' | RW times %g'%q)
def cert1(k,scale):
    name,f,te,sg,L,T,n,e=J[k]; K=KS if f==0 else KA; out=[]; worst=0; nb=0; ns=0; sec=0; lv=0
    for reg,tabl,rw,mw,eu in PLAN[k]:
        x=dict(ALLBAD=1,RW=rw*scale)
        if f==0: x['STRIPS']=1
        if k in (6,11,14,112): x['EXC']=k
        if eu is not None: x['EU']=eu
        if tabl: x['TAB']=lowered(k) if k in LOWER else '%s/tab_%d'%(W,k)
        A,B,m=L,T,n
        if reg:
            m=[1,1]
            if tabl: x['REG']=','.join(map(str,reg))       # a part of the chart, with the tables of the whole chart
            else: A,B=reg[:2],reg[2:]
        t0=time.time()
        r=subprocess.run([str(v) for v in ['timeout',TO,W+'/cert',f,te,sg,1,A[0],A[1],B[0],B[1],K,mw,*m]],cwd=W,env=env_of(e,**x),capture_output=True,text=True)
        sec+=time.time()-t0; o=[l for l in r.stdout.split('\n') if 'SUM fam' in l]; b=[l for l in r.stdout.split('\n') if l.startswith(' bad')]
        if not o or r.returncode or not o[0].endswith('bad %d'%len(b)): return False,'NOT FINISHED rc %d %s'%(r.returncode,r.stderr[-150:].replace('\n',' '))
        q=re.search(r'left to strips (\d+) .* K (\d+) worst (\d+) leaves (\d+)',o[0]); assert int(q[2])==K
        worst=max(worst,int(q[3])); lv+=int(q[4]); ns+=int(q[1])
        out.append('run %s K %d worst %s leaves %s strips %s listed %d'%(' '.join(map(str,reg if reg else [*L,*T])),K,q[3],q[4],q[1],len(b))); out+=[l.strip() for l in b]
    if k in LOWER: os.remove('%s/low_%d'%(W,k))
    open('%s/boxes/%d.txt'%(W,k),'w').write('\n'.join(out)+'\n')
    rest,how=ledger.chart(k,ledger.read('%s/boxes/%d.txt'%(W,k)))
    ok=not rest and worst<=K
    return ok,'K %d worst %d rectangles %d left to strips %d runs %d %.0fs%s%s'%(K,worst,lv,ns,len(PLAN[k]),sec,' | '+', '.join('%d %s'%(v,a) for a,v in sorted(how.items())) if how else '',' | %d PARTS NOT CLOSED, e.g. %s'%(len(rest),rest[:3]) if rest else '')
def one(k):
    dn='%s/done/%d'%(W,k)
    if os.environ.get('RESUME') and os.path.exists(dn):
        z=json.load(open(dn))
        if z[1] and z[3][0] and (os.environ.get('DROP') or os.path.exists('%s/tab_%d'%(W,k))): return tuple(z)
    k,ok,m=orders(k); r=(False,'not run (orders failed)'); tab='%s/tab_%d'%(W,k)
    if ok and hashlib.sha256(open(tab,'rb').read()).hexdigest()!=SHA['tab_%d'%k]: ok,m=False,'TABLE DIFFERS from orders/stored_tables.sha256'
    if ok: r=cert(k) if PLAN[k] else (True,'not used, only the table')
    if os.environ.get('DROP') and k not in (68,69) and os.path.exists(tab): os.remove(tab)
    json.dump([k,ok,m,r],open(dn+'.new','w')); os.replace(dn+'.new',dn)
    return k,ok,m,r
idx=ONLY or sorted(PLAN)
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
    print('%-4d %-36s %-4d %-14s %-10s %s'%(k,name[:36],f,'%s,%s'%(te,sg),'ok' if OK[k] else 'FAIL',('closed ' if ok else 'NOT CLOSED: ')+m[:250]))
print('TOTAL %d charts, NOT CLOSED %d, time %.0fs'%(len(idx),nb,time.time()-t0)); print('charts used in the covering: %d'%sum(bool(PLAN[k]) for k in idx))
sys.exit(1 if nb else 0)
