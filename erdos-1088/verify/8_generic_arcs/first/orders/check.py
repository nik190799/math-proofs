# check.py TAB ITAB DUMP1 [DUMP2 ...]
# TAB = stored table, ITAB = interval table (certified upper bounds v >= true order), DUMPi = independent mod-p runs.
# A stored order k with 0 < k <= NCUT is accepted iff in EVERY run m:  k <= min over the sign orbit of m,
#   or  (v >= 0 on the orbit, sum_orbit v == sum_orbit m, and k <= v).   Exit status 1 if anything is rejected.
import numpy as np,sys,os
def load(fn):
    b=np.fromfile(fn,np.int8); p=0; R=[]
    for _ in 'LT':
        n=int(b[p:p+4].copy().view(np.int32)[0]); p+=4
        if n==0: R.append(None); continue
        o=[]
        for m,sh in((n,(n//2,2)),(n,(n//2,2)),(32,(16,2)),(n*n*130,(n,n,130)),(n*32,(n,32))): o.append(b[p:p+m].reshape(sh).astype(int)); p+=m
        R.append([x.astype(np.int16) for x in o])
    assert p==len(b); return R
s6=[2,3,0,1,4,5,7,6,8,11,12,9,10]; s4=[0,2,1,3,4,6,5,10,12,11,7,9,8]
SW=np.array([13*g+(s6 if g<6 else s4)[i] for g in range(10) for i in range(13)])
NCUT=int(os.environ.get('NCUT','8'))
# The interval tables are built with NT = NU = 8, so v <= 9, while a run with -DNT=12 or -DNU=12 can report m up to 13.
# The chaining of (r2) (sum_orbit v == sum_orbit m, each v >= min(s,9)) then breaks: m is capped at MCAP = 9 in (r2),
# which is the cap of the interval table.  (r1) is unaffected, since every stored order used is at most NCUT = 8.
MCAP=int(os.environ.get('MCAP','9'))
def orbit_f(m,flip,same,iu):
    mt=np.transpose(m,(1,0,2))[:,:,SW]
    msym=np.where(iu[:,:,None],m,mt)          # value for the ordered pair (a,b), any order
    orb=[msym, msym[flip], msym[:,flip], msym[np.ix_(flip,flip)]]
    own=[m, m[:,:,SW]]
    return orb,own
def check(tab,itab,runs):
    T=load(tab); A=load(itab); Bs=[load(r) for r in runs]; out=[]; totpos=0; totrej=0
    for w,E in enumerate('UT'):
        a=T[w]
        if a is None:
            assert A[w] is None and all(B[w] is None for B in Bs); continue
        N=a[0].shape[0]*2; n=N//2; rej=0; pos=0
        # The disc/num/D4 entries of the stored table must EQUAL the interval orders A_k
        # (Appendix A.5 uses v = k for these, not only k <= v). Assert it instead of relying on an outside check.
        for q,nm in (((0,'disc'),(1,'num'),(2,'D4')) if not os.environ.get('NOASSERT') else ()):   # NOASSERT=1 tests the run-based rules alone
            d=np.argwhere(a[q][...,w]!=A[w][q][...,w])
            assert len(d)==0, 'stored %s != interval A_k on edge %s at %s (stored %s, A_k %s)'%(nm,E,d[:5].tolist(),a[q][...,w][tuple(d[0])],A[w][q][...,w][tuple(d[0])])
        for q in range(3):
            x=a[q][...,w]; need=(x>0)&(x<=NCUT); pos+=int(need.sum())
            for B in Bs: rej+=int((need&~(x<=B[w][q][...,w])).sum())
        single=np.array([all((B[w][3][2*k+1]<0).all() and (B[w][3][:,2*k+1]<0).all() and (B[w][4][2*k+1]<0).all() for B in Bs) for k in range(n)])
        flip=np.arange(N)
        for k in range(n):
            if not single[k]: flip[2*k],flip[2*k+1]=2*k+1,2*k
        iu=np.triu(np.ones((N,N),bool),1); same=(np.arange(N)[:,None]//2==np.arange(N)[None,:]//2)&iu
        fa=a[3]; need=(fa>0)&(fa<=NCUT)&iu[:,:,None]; pos+=int(need.sum())
        vo,vw=orbit_f(A[w][3],flip,same,iu)
        vmin=np.where(same[:,:,None],np.min(vw,axis=0),np.min(vo,axis=0)); vsum=np.where(same[:,:,None],np.sum(vw,axis=0),np.sum(vo,axis=0))
        ok=np.ones(fa.shape,bool)
        for B in Bs:
            mo,mw=orbit_f(B[w][3],flip,same,iu)
            mmin=np.where(same[:,:,None],np.min(mw,axis=0),np.min(mo,axis=0))
            moc,mwc=orbit_f(np.minimum(B[w][3],MCAP),flip,same,iu)   # m capped at MCAP for (r2): see MCAP above
            msum=np.where(same[:,:,None],np.sum(mwc,axis=0),np.sum(moc,axis=0))
            r1=(fa<=mmin)&(mmin>=0); r2=(vmin>=0)&(mmin>=0)&(vsum==msum)&(fa<=A[w][3])
            ok&=r1|r2
        bad=need&~ok; rej+=int(bad.sum())
        if os.environ.get('DBG'):
            for i,j,e in np.argwhere(bad)[:5]: print('rej',E,i,j,e,'k',fa[i,j,e],'v',A[w][3][i,j,e],'vorb',[o[i,j,e] for o in (vw if same[i,j] else vo)],'morb',[o[i,j,e] for o in (orbit_f(Bs[0][w][3],flip,same,iu)[1 if same[i,j] else 0])])
        ta=a[4]; needt=(ta>0)&(ta<=NCUT); pos+=int(needt.sum()); okt=np.ones(ta.shape,bool); va=A[w][4]
        for B in Bs:
            m=B[w][4]; mmin=np.minimum(m,m[flip]); mc=np.minimum(m,MCAP); msum=mc+mc[flip]
            okt&=((ta<=mmin)&(mmin>=0))|((np.minimum(va,va[flip])>=0)&(mmin>=0)&(va+va[flip]==msum)&(ta<=va))
        rej+=int((needt&~okt).sum())
        out.append('%s: positive %d rejected %d'%(E,pos,rej)); totpos+=pos; totrej+=rej
    return totpos,totrej,'; '.join(out)
if __name__=='__main__':
    # With no runs every test above is an empty conjunction and everything would be "accepted": refuse, and demand
    # at least MINRUNS run dumps (run_orders.py passes MINRUNS = RUNS).
    MINRUNS=max(1,int(os.environ.get('MINRUNS','1')))
    if len(sys.argv[3:])<MINRUNS:
        print('TOO FEW RUNS: %d given, %d needed - nothing would be checked, FAIL'%(len(sys.argv[3:]),MINRUNS)); sys.exit(2)
    p,r,s=check(sys.argv[1],sys.argv[2],sys.argv[3:]); print('positive',p,'rejected',r,'|',s); sys.exit(1 if r else 0)
