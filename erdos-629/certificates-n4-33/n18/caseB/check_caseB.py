# Exact verifier for census18: kinds M2 (2 hit + 3 nc triples) and H (3 + 3 hit triples) on |U| = 16, N_out = 19.
# 1. Rebuilds both censuses (census.py) and checks completeness: sum over classes of (orbit size x point labelings)
#    must equal the number of labelled ordered systems.
# 2. For every class: loads the law (integer mass per occupancy vector), checks every support vector is a valid
#    occupancy vector of the right total, computes p exactly (integers) and tests 19*p < 1.
# 3. For the 3 worst classes of each kind recomputes p by brute force over all 2^16 sets Z and all 1820 4-sets.
import sys, json, gzip, itertools, math, time
from collections import Counter
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lib'))
from census18 import census, H_group, M_group, apply
from grouplaw import groups, valid, matrices, exact_value
NOUT=19; M=16
def completeness(cl,group,fam):
    tot=0
    for ty in cl:
        orb=len({apply(ty,p) for p in group})
        mult=Counter(ty); 
        if len(ty)<M: mult[0]=M-len(ty)
        lab=math.factorial(M)
        for v in mult.values(): lab//=math.factorial(v)
        tot+=orb*lab
    T=math.comb(M,3); want=1
    for f in set(fam):
        k=fam.count(f)
        for i in range(k): want*=T-i
    return tot,want
def brute(ty,hitcols,nccols,law):
    import numpy as np
    gt,gs=groups(ty)
    pts=list(ty)+[0]*(M-len(ty))
    mass={tuple(k):c for k,c in law}
    Z=np.arange(1<<M,dtype=np.int64)
    occ=np.zeros((1<<M,len(gt)),dtype=np.int64)
    for i in range(M): occ[:,gt.index(pts[i])]+=(Z>>i)&1
    w=np.array([mass.get(tuple(map(int,k)),0) for k in occ],dtype=np.int64)
    sup=w>0; Zs=Z[sup]; ws=w[sup]
    assert int(ws.max())*len(ws)<2**62
    # validity from the definition on the actual sets
    for col in hitcols:
        m=sum(1<<i for i in range(M) if pts[i]>>col&1); assert ((Zs&m)!=0).all()
    for col in nccols:
        m=sum(1<<i for i in range(M) if pts[i]>>col&1); assert ((Zs&m)!=m).all()
    best=0
    for S in itertools.combinations(range(M),4):
        s=sum(1<<i for i in S)
        best=max(best,int(ws[(Zs&s)==s].sum()),int(ws[(Zs&s)==0].sum()))
    return best,int(ws.sum())
def main():
    t=time.time(); allok=True
    for kind,fam,grp,hc,nc,f in (('M2',[0,0,1,1,1],M_group(),[0,1],[2,3,4],'laws_M2.json.gz'),
                                  ('H',[0,0,0,1,1,1],H_group(),[0,1,2,3,4,5],[],'laws_H.json.gz')):
        if len(sys.argv)>1 and kind!=sys.argv[1]: continue
        cl=census(fam,grp); tot,want=completeness(cl,grp,fam)
        print(kind,'census',len(cl),'classes; labelled systems',tot,'expected',want,'OK' if tot==want else 'MISMATCH',flush=True)
        allok&= tot==want
        laws={tuple(e['types']):e['law'] for e in json.load(gzip.open(f,'rt'))}
        worst=[]; fails=0
        for ty in cl:
            law=laws[ty]; gt,gs=groups(ty)
            for k,c in law:
                assert len(k)==len(gs) and all(0<=a<=g for a,g in zip(k,gs)) and isinstance(c,int) and c>0
                assert valid(k,gt,gs,hc,nc), (ty,k)
            K=[tuple(k) for k,_ in law]; assert len(set(K))==len(K)
            St,IN,OUT,DEN=matrices(gs,K)
            num,den=exact_value(IN,OUT,DEN,[c for _,c in law])
            if not NOUT*num<den: fails+=1
            worst.append((num*10**12//den,num,den,ty))
        worst.sort(reverse=True)
        print(kind,'laws checked: fails',fails,'; worst 19p = 19*%d/%d = %.6f'%(worst[0][1],worst[0][2],NOUT*worst[0][1]/worst[0][2]),'class',worst[0][3],flush=True)
        allok&= fails==0
        for _,num,den,ty in worst[:3]:
            b,tot=brute(ty,hc,nc,laws[ty])
            agree= b*den==num*tot
            print('  brute force',ty,'19p = %.6f'%(NOUT*b/tot),'agrees' if agree else 'DISAGREES',flush=True)
            allok&=agree
    print('n=18 case B, kinds',sys.argv[1:] or 'M2 and H',', N_out=19:', 'CERTIFIED' if allok else 'FAILED', '(%.0fs)'%(time.time()-t))
main()
