# Exact verifier for case (gamma) of palette n = 17 at N = 32 (proof.md, sec. 1). |U| = 15.
# Part A (base kinds, x blue / y red, both (3,3)-colours of degree 6):
#   K1 = (2 hit, 3 nc) at N_out = 21, each family of excess <= 2   (m = 1)
#   K2 = (2 hit, 2 nc) at N_out = 22, each family of excess <= 1   (m = 2, one common list on each side)
#   K3 = (1 hit, 3 nc) at N_out = 22, each family of excess <= 1   (m = 2, both common lists on one side)
#   The census of each kind is rebuilt UNRESTRICTED (gl15.census), checked complete by the labelled count
#   sum(orbit x labelings) = (455)_h (455)_nc, and then filtered by the (isomorphism-invariant) excess condition.
#   Every filtered class either has a fixed-bit law with N_out*p < 1 (exact), or is a 'failing base class'.
# Part B (free x-bit): for each failing base class, ALL labelled extension families E on the stored representative
#   are enumerated (ext.extensions: K1: 3 distinct triples, excess(H u E) <= 2; K2: 2 distinct triples + 1 pair,
#   excess(H u E u Q) <= 1); every canonical extension class must carry a law valid for the union of the branches
#   b1 = (meet H, contain no N), b2 = (contain no N, no E, no Q); exact N_out*p < 1.
# Part C: m = 3 kinds (1,2) and (0,3) at N_out = 23 with Mstar's certified laws (sha256 checked), unrestricted census.
# Part D: brute force over all 2^15 sets Z for the worst classes of every part (validity on actual sets, p exact).
import sys, json, gzip, itertools, math, time, hashlib
from collections import Counter
import numpy as np
from gl15 import census, fam_perms, apply, groups, matrices, exact_value, M
from ext import extensions, sets_of
assert M==15
def completeness(cl,group,fam):
    tot=0
    for ty in cl:
        orb=len({apply(ty,p) for p in group}); mult=Counter(ty)
        if len(ty)<M: mult[0]=M-len(ty)
        lab=math.factorial(M)
        for v in mult.values(): lab//=math.factorial(v)
        tot+=orb*lab
    want=1
    for f in set(fam):
        for i in range(fam.count(f)): want*=math.comb(M,3)-i
    return tot,want
def bvalid(k,gt,gs,branches):
    for hit,nc in branches:
        if all(any(k[j]>0 for j in range(len(gt)) if (gt[j]>>c)&1) for c in hit) and \
           not any(all(k[j]==gs[j] for j in range(len(gt)) if (gt[j]>>c)&1) for c in nc): return True
    return False
def check_law(ty,law,branches,NOUT):
    gt,gs=groups(ty)
    for k,c in law:
        assert len(k)==len(gs) and all(0<=a<=g for a,g in zip(k,gs)) and isinstance(c,int) and c>0
        assert bvalid(k,gt,gs,branches),(ty,k)
    K=[tuple(k) for k,_ in law]; assert len(set(K))==len(K)
    St,IN,OUT,DEN=matrices(gs,K); pin,pout,den=exact_value(IN,OUT,DEN,[c for _,c in law]); num=max(pin,pout)
    return NOUT*num<den,num,den
def brute(ty,ncols,branches,law):
    gt,gs=groups(ty); pts=list(ty)+[0]*(M-len(ty)); mass={tuple(k):c for k,c in law}
    Z=np.arange(1<<M,dtype=np.int64); occ=np.zeros((1<<M,len(gt)),dtype=np.int64)
    for i in range(M): occ[:,gt.index(pts[i])]+=(Z>>i)&1
    w=np.array([mass.get(tuple(map(int,k)),0) for k in occ],dtype=np.int64)
    sup=w>0; Zs=Z[sup]; ws=w[sup]; assert int(ws.max())*len(ws)<2**62
    msk=[sum(1<<i for i in range(M) if pts[i]>>c&1) for c in range(ncols)]
    ok=np.zeros(len(Zs),dtype=bool)
    for hit,nc in branches:
        b=np.ones(len(Zs),dtype=bool)
        for c in hit: b&=(Zs&msk[c])!=0
        for c in nc: b&=(Zs&msk[c])!=msk[c]
        ok|=b
    assert ok.all()
    best=0
    for S in itertools.combinations(range(M),4):
        s=sum(1<<i for i in S); best=max(best,int(ws[(Zs&s)==s].sum()),int(ws[(Zs&s)==0].sum()))
    return best,int(ws.sum())
def fexc(ty,cols):
    m=sum(1<<c for c in cols); return sum(max(0,bin(t&m).count('1')-1) for t in ty)
def main():
    t0=time.time(); D=json.load(gzip.open('laws_gamma.json.gz','rt')); allok=True; worst_all=[]
    EXT={(e['kind'],tuple(e['base'])):{tuple(c['types']):c['law'] for c in e['classes']} for e in D['ext']}
    used_ext=set()
    for name,key,h,nc,cap,NOUT,ext in [('K1','2_3_e2',2,3,2,21,(3,0,2)),('K2','2_2_e1',2,2,1,22,(2,1,1)),('K3','1_3_e1',1,3,1,22,None)]:
        e=D[key]; assert e['NOUT']==NOUT
        fam=[0]*h+[1]*nc; grp=fam_perms(fam,h+nc); H=list(range(h)); N=list(range(h,h+nc))
        full=census(fam,[3]*(h+nc),grp); tot,want=completeness(full,grp,fam); ok=tot==want
        cl=[ty for ty in full if fexc(ty,H)<=cap and fexc(ty,N)<=cap]
        laws={tuple(c['types']):c['law'] for c in e['classes']}; ok&=set(laws)==set(cl)
        nb=0; fails=0; wb=[]; wext=[]
        for ty in cl:
            good,num,den=check_law(ty,laws[ty],[(H,N)],NOUT); wb.append((num/den,ty,laws[ty],[(H,N)],h+nc))
            if good: continue
            nb+=1
            if ext is None or (name,ty) not in EXT: fails+=1; continue
            ne,nq,ecap=ext; used_ext.add((name,ty))
            ecl,cnt,efam=extensions(ty,h,nc,ne,nq,ecap); el=EXT[(name,ty)]
            if set(ecl)!=set(el): fails+=1; print('  extension list mismatch',ty); continue
            E=list(range(h+nc,h+nc+ne+nq)); br=[(H,N),([],N+E)]
            for ety in ecl:
                g2,num2,den2=check_law(ety,el[ety],br,NOUT)
                if not g2: fails+=1
                wext.append((num2/den2,ety,el[ety],br,h+nc+ne+nq))
            print('  %s base class %s: fixed-bit %d*p = %.6f fails; %d labelled extensions, %d classes, worst free-x-bit %d*p = %.6f'%(
                name,ty,NOUT,NOUT*num/den,cnt,len(ecl),NOUT,NOUT*max(w[0] for w in wext[-len(ecl):])),flush=True)
        wb.sort(key=lambda r:-r[0]); good_b=[r for r in wb if NOUT*r[0]<1]
        print('%s (%d hit, %d nc) N_out=%d: unrestricted census %d classes, labelled %d / expected %d %s; restricted (excess<=%d) %d classes; '
              '%d certified with fixed bits (worst %d*p = %.6f), %d sent to extensions; fails %d'%(name,h,nc,NOUT,len(full),tot,want,
              'OK' if tot==want else 'MISMATCH',cap,len(cl),len(cl)-nb,NOUT,NOUT*good_b[0][0],nb,fails),flush=True)
        allok&=ok and fails==0
        worst_all+= [(NOUT,)+r for r in good_b[:2]]+[(NOUT,)+r for r in sorted(wext,key=lambda r:-r[0])[:2]]
    allok&= used_ext==set(EXT)
    # Part C
    f='laws_Mstar.json.gz'; hsh=hashlib.sha256(open(f,'rb').read()).hexdigest()
    okh= hsh=='545b30f6afe85d37b863a97e2a7a7cfc1ad3f63eb74ae13e67463ff3480a56b2'; allok&=okh
    DM=json.load(gzip.open(f,'rt'))
    for h,nc in [(1,2),(0,3)]:
        fam=[0]*h+[1]*nc; grp=fam_perms(fam,h+nc); H=list(range(h)); N=list(range(h,h+nc))
        cl=census(fam,[3]*(h+nc),grp); tot,want=completeness(cl,grp,fam)
        laws={tuple(c['types']):c['law'] for c in DM['%d_%d'%(h,nc)]['classes']}; ok=tot==want and set(laws)==set(cl)
        res=[(check_law(ty,laws[ty],[(H,N)],23),ty) for ty in cl]; fails=sum(1 for r in res if not r[0][0])
        w=max(res,key=lambda r:r[0][1]/r[0][2])
        print('m=3 kind (%d hit, %d nc) N_out=23 (Mstar laws, sha256 %s): %d classes, labelled %s; fails %d; worst 23*p = %.6f'%(
            h,nc,'OK' if okh else 'BAD',len(cl),'OK' if tot==want else 'MISMATCH',fails,23*w[0][1]/w[0][2]),flush=True)
        allok&=ok and fails==0; worst_all.append((23,w[0][1]/w[0][2],w[1],laws[w[1]],[(H,N)],h+nc))
    # Part D
    for NOUT,v,ty,law,br,ncols in worst_all:
        b,tt=brute(ty,ncols,br,law); ag=abs(b/tt-v)<1e-15 and NOUT*b<tt; allok&=ag
        print('  brute force %s N_out=%d: %d*p = %.6f %s'%(ty,NOUT,NOUT,NOUT*b/tt,'agrees' if ag else 'DISAGREES'),flush=True)
    print('Case (gamma) kinds:','CERTIFIED' if allok else 'FAILED','(%.0fs)'%(time.time()-t0))
if __name__=="__main__": main()
