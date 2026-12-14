# Exact verifier for case (alpha) of palette n = 17 at N = 32 (proof.md, sec. 2): every colour has r >= 4, |L| = 16+e, -12 <= e <= -1.
# 1. Rebuilds every census used (gl15.census), checks completeness by the labelled count, checks every law (support validity,
#    exact p_in, p_out) and computes exact kind values:
#      unsided kinds  (h hit, nc nc): P = max_class min-law max(p_in,p_out)       [Mstar laws (sha256) + new (1,4)]
#      restricted K3 (1,3), nc family excess <= 1                                  [laws_gamma.json.gz]
#      sided B kinds  (t meet triples + q meet pairs) at (Lo,Ro): max_class (Lo p_out + Ro p_in)   [laws_alpha.json.gz]
#      sided M kind   (1 hit, 4 nc) at (9,12)                                      [laws_alpha.json.gz]
# 2. Enumerates every cell (e; x = (d,l,r); y = (d,l,r); m_L; m_R) of two low colours and checks that some option is certified.
# 3. The only open cell must be e = -4, (7;3,4) x (7;3,4), (m_L,m_R) = (1,0); for it, lists the failing B(4,1) classes at (7,12)
#    and checks the two properties used in Lemma A4 (no triple disjoint from all other sets; at most 2 'eligible' points).
# 4. Brute force over 2^15 for the worst class of each new kind.
import sys, json, gzip, itertools, math, time, hashlib
from fractions import Fraction as F
from collections import Counter
import numpy as np
from gl15 import census, fam_perms, apply, groups, matrices, exact_value, M
from check_gamma import bvalid, brute, fexc
def completeness(cl,group,fam,sizes):
    tot=0
    for ty in cl:
        orb=len({apply(ty,p) for p in group}); mult=Counter(ty)
        if len(ty)<M: mult[0]=M-len(ty)
        lab=math.factorial(M)
        for v in mult.values(): lab//=math.factorial(v)
        tot+=orb*lab
    want=1
    for f in set(fam):
        cols=[c for c in range(len(fam)) if fam[c]==f]
        for i in range(len(cols)): want*=math.comb(M,sizes[cols[0]])-i
    return tot,want
def law_vals(ty,law,branches):
    gt,gs=groups(ty)
    for k,c in law:
        assert len(k)==len(gs) and all(0<=a<=g for a,g in zip(k,gs)) and isinstance(c,int) and c>0
        assert bvalid(k,gt,gs,branches),(ty,k)
    K=[tuple(k) for k,_ in law]; assert len(set(K))==len(K)
    St,IN,OUT,DEN=matrices(gs,K); return exact_value(IN,OUT,DEN,[c for _,c in law])
OK=True; WORST=[]
def kind(fam,sizes,classes,branches,split=None,filt=None,label=''):
    global OK
    grp=fam_perms(fam,len(fam)); cl=census(fam,sizes,grp); tot,want=completeness(cl,grp,fam,sizes)
    if filt: cl=[c for c in cl if filt(c)]
    laws={tuple(c['types']):c['law'] for c in classes}; ok= tot==want and set(laws)==set(cl); OK&=ok
    vals={}
    for ty in cl:
        pin,pout,den=law_vals(ty,laws[ty],branches)
        vals[ty]=F(max(pin,pout),den) if split is None else F(split[0]*pout+split[1]*pin,den)
    w=max(vals,key=vals.get)
    print('  %-28s census %5d classes, labelled %s; worst %s = %.6f'%(label,len(cl),'OK' if tot==want else 'MISMATCH',
          'p' if split is None else 'Lo*p_out+Ro*p_in',float(vals[w])),flush=True)
    WORST.append((label,w,laws[w],branches,len(fam),split,vals[w]))
    return vals
def main():
    t0=time.time(); global OK
    f='laws_Mstar.json.gz'; OK&= hashlib.sha256(open(f,'rb').read()).hexdigest()=='545b30f6afe85d37b863a97e2a7a7cfc1ad3f63eb74ae13e67463ff3480a56b2'
    DM=json.load(gzip.open(f,'rt')); DG=json.load(gzip.open('laws_gamma.json.gz','rt')); DA=json.load(gzip.open('laws_alpha.json.gz','rt'))
    PM={}
    print('unsided kinds (x blue, y red; by complement (0,k) = k meet triples):')
    for key in ['2_3','2_2','1_3','1_2','0_3','1_1','0_2','0_1','0_0','0_4','0_5','0_6']:
        h,nc=map(int,key.split('_')); fam=[0]*h+[1]*nc
        v=kind(fam,[3]*(h+nc),DM[key]['classes'],[(list(range(h)),list(range(h,h+nc)))],label='(%d,%d) Mstar'%(h,nc)); PM[(h,nc)]=max(v.values())
    v=kind([0,1,1,1,1],[3]*5,DA['M14_20'],[([0],[1,2,3,4])],label='(1,4) new'); PM[(1,4)]=max(v.values())
    v=kind([0,1,1,1],[3]*4,DG['1_3_e1']['classes'],[([0],[1,2,3])],filt=lambda ty:fexc(ty,[1,2,3])<=1 and fexc(ty,[0])<=1,label='K3 (1,3) nc-excess<=1')
    PK3=max(v.values())
    print('sided kinds:'); BV={}; FAIL41=None
    for key,cls in DA['B'].items():
        t,q,Lo,Ro=map(int,key.split('_')); fam=[0]*t+[1]*q
        v=kind(fam,[3]*t+[2]*q,cls,[(list(range(t+q)),[])],split=(Lo,Ro),label='B t=%d q=%d (%d,%d)'%(t,q,Lo,Ro))
        BV[(t,q,Lo,Ro)]=max(v.values())
        if (t,q,Lo,Ro)==(4,1,7,12): FAIL41=[ty for ty in v if v[ty]>=1]
    v=kind([0,1,1,1,1],[3]*5,DA['Ms']['1_4_9_12'],[([0],[1,2,3,4])],split=(9,12),label='M (1,4) (9,12)'); MS={(1,4,9,12):max(v.values())}
    def pm_ok(h,nc,NOUT):
        for (u,w),p in PM.items():
            for uu,vv in [(u,w),(w,u)]:
                if uu>=h and vv>=nc and NOUT*p<1: return '(%d,%d)'%(u,w)
        return None
    def b_ok(t,q,Lo,Ro):
        for (tt,qq,L2,R2),v in BV.items():
            if tt>=t and qq>=q and L2>=Lo and R2>=Ro and v<1: return 'B%s'%((tt,qq,L2,R2),)
        return None
    def ms_ok(h,nc,Lo,Ro):
        for (hh,nn,L2,R2),v in MS.items():
            for a,b,x,y in [(hh,nn,L2,R2),(nn,hh,R2,L2)]:
                if a>=h and b>=nc and x>=Lo and y>=Ro and v<1: return 'Ms%s'%((hh,nn,L2,R2),)
        return None
    print('cells:'); opn=[]; ncell=0; use=Counter()
    for e in range(-12,0):
        slack=-4-4*e; T=[(d,d-r,r) for d in (6,7) for r in range(4,d+1) if r-4<=slack]
        for X in T:
            for Y in T:
                if (X[1],X[0])>(Y[1],Y[0]) and False: pass
                if (X[2]-4)+(Y[2]-4)>slack: continue
                mmax=3 if min(X[0],Y[0])==6 else 6
                for mL in range(min(X[1],Y[1])+1):
                    for mR in range(min(X[2],Y[2])+1):
                        m=mL+mR
                        if not 1<=m<=mmax: continue
                        NOUT=32-X[0]-Y[0]+m; Lo=16+e-X[1]-Y[1]+mL; Ro=16-e-X[2]-Y[2]+mR
                        if Lo<0 or Ro<0: continue
                        ncell+=1; t=X[1]+Y[1]-2*mL; q=mL; how=None
                        if q==0: how=pm_ok(0,t,NOUT)
                        if not how: how=b_ok(t,q,Lo,Ro)
                        for h,nc,dn in [(X[1]-mL,Y[2]-mR,Y[0]),(Y[1]-mL,X[2]-mR,X[0])]:
                            if how: break
                            how=pm_ok(h,nc,NOUT)
                            if not how and dn==6 and m==2 and h<=1 and nc<=3 and NOUT*PK3<1: how='K3'
                            if not how: how=ms_ok(h,nc,Lo,Ro)
                        if how: use[how]+=1
                        else: opn.append((e,X,Y,mL,mR,(t,q,Lo,Ro)))
    print('  %d ordered cells checked over e = -12..-1; options used: %s'%(ncell,dict(use)))
    for o in opn: print('  OPEN cell',o)
    expect={(-4,(7,3,4),(7,3,4),1,0,(4,1,7,12))}; okopen= set(opn)==expect; OK&=okopen
    print('Lemma A4 data: B(4,1) at (7,12) failing classes:',FAIL41)
    for ty in FAIL41:
        pts=list(ty); tri=[sum(1 for t in pts if t>>c&1) for c in range(5)]
        sets=[[i for i,t in enumerate(pts) if t>>c&1] for c in range(5)]
        iso=any(all(not set(sets[c])&set(sets[d]) for d in range(5) if d!=c) for c in range(4))
        elig=sum(1 for t in pts if ((t>>4)&1 and bin(t&15).count('1')==0) or (not (t>>4)&1 and bin(t&15).count('1')==2))
        print('   class',ty,': a triple disjoint from all other sets:',iso,'; eligible points:',elig); OK&= (not iso) and elig<=2
    print('brute force (worst class of each new kind):')
    for label,ty,law,br,ncols,split,val in WORST:
        if 'Mstar' in label: continue
        gt,gs=groups(ty); pts=list(ty)+[0]*(M-len(ty)); mass={tuple(k):c for k,c in law}
        Z=np.arange(1<<M,dtype=np.int64); occ=np.zeros((1<<M,len(gt)),dtype=np.int64)
        for i in range(M): occ[:,gt.index(pts[i])]+=(Z>>i)&1
        w=np.array([mass.get(tuple(map(int,k)),0) for k in occ],dtype=np.int64); sup=w>0; Zs=Z[sup]; ws=w[sup]
        msk=[sum(1<<i for i in range(M) if pts[i]>>c&1) for c in range(ncols)]; good=np.zeros(len(Zs),dtype=bool)
        for hit,nc in br:
            b=np.ones(len(Zs),dtype=bool)
            for c in hit: b&=(Zs&msk[c])!=0
            for c in nc: b&=(Zs&msk[c])!=msk[c]
            good|=b
        pin=pout=0
        for S in itertools.combinations(range(M),4):
            s=sum(1<<i for i in S); pin=max(pin,int(ws[(Zs&s)==s].sum())); pout=max(pout,int(ws[(Zs&s)==0].sum()))
        tot=int(ws.sum()); bv=F(max(pin,pout),tot) if split is None else F(split[0]*pout+split[1]*pin,tot)
        ag= good.all() and bv==val; OK&=ag; print('  %-28s %.6f %s'%(label,float(bv),'agrees' if ag else 'DISAGREES'),flush=True)
    print('Case (alpha):','CERTIFIED (all cells closed except the Lemma A4 cell, whose failing classes have the required properties)' if OK else 'FAILED','(%.0fs)'%(time.time()-t0))
main()
