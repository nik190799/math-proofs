# Exact verifier for Lemma M* (n = 17, N = 32, |U| = 15).
# For each kind (h hit triples, nc not-contained triples, N_out):
#  1. rebuilds the census (gl15.census: h distinct triples + nc distinct triples on 15 points, modulo S_h x S_nc and
#     renaming points) and checks completeness: sum over classes of orbit size x point labelings = (455)_h (455)_nc;
#  2. for every class loads the law (integer mass per occupancy vector of the point-type groups), checks that every
#     support vector is a valid occupancy vector (Z meets each hit triple, contains no nc triple), computes p exactly
#     (max over 4-set types of Pr[S in Z], Pr[S cap Z empty]) and tests N_out*p < 1 in integers;
#  3. for the 2 worst classes of each kind recomputes p by brute force over all 2^15 sets Z and all 1365 4-sets.
import sys, json, gzip, itertools, math, time
from collections import Counter
import numpy as np
from gl15 import census, fam_perms, apply, groups, valid, matrices, exact_value, M
assert M==15
def completeness(cl,group,fam):
    tot=0
    for ty in cl:
        orb=len({apply(ty,p) for p in group})
        mult=Counter(ty)
        if len(ty)<M: mult[0]=M-len(ty)
        lab=math.factorial(M)
        for v in mult.values(): lab//=math.factorial(v)
        tot+=orb*lab
    T=math.comb(M,3); want=1
    for f in set(fam):
        k=fam.count(f)
        for i in range(k): want*=T-i
    return tot,want
def brute(ty,hc,nc,law):
    gt,gs=groups(ty); pts=list(ty)+[0]*(M-len(ty))
    mass={tuple(k):c for k,c in law}
    Z=np.arange(1<<M,dtype=np.int64); occ=np.zeros((1<<M,len(gt)),dtype=np.int64)
    for i in range(M): occ[:,gt.index(pts[i])]+=(Z>>i)&1
    w=np.array([mass.get(tuple(map(int,k)),0) for k in occ],dtype=np.int64)
    sup=w>0; Zs=Z[sup]; ws=w[sup]; assert int(ws.max())*len(ws)<2**62
    for col in hc:
        m=sum(1<<i for i in range(M) if pts[i]>>col&1); assert ((Zs&m)!=0).all()
    for col in nc:
        m=sum(1<<i for i in range(M) if pts[i]>>col&1); assert ((Zs&m)!=m).all()
    best=0
    for S in itertools.combinations(range(M),4):
        s=sum(1<<i for i in S)
        best=max(best,int(ws[(Zs&s)==s].sum()),int(ws[(Zs&s)==0].sum()))
    return best,int(ws.sum())
def main():
    t=time.time(); D=json.load(gzip.open('laws_Mstar.json.gz','rt')); allok=True
    need={(2,3):20,(2,2):21,(1,3):21,(1,2):22,(0,3):22,(1,1):23,(0,2):23,(0,1):24,(0,0):25}
    if len(sys.argv)>1 and sys.argv[1]=='H': need={(0,4):22,(0,5):21,(0,6):19}
    for (h,nc),NOUT in need.items():
        e=D['%d_%d'%(h,nc)]; assert e['NOUT']==NOUT
        fam=[0]*h+[1]*nc; grp=fam_perms(fam,h+nc); hc=list(range(h)); ncc=list(range(h,h+nc))
        cl=census(fam,[3]*(h+nc),grp); tot,want=completeness(cl,grp,fam)
        laws={tuple(c['types']):c['law'] for c in e['classes']}
        ok= tot==want and set(laws)==set(cl); fails=0; worst=[]
        for ty in cl:
            law=laws[ty]; gt,gs=groups(ty)
            for k,c in law:
                assert len(k)==len(gs) and all(0<=a<=g for a,g in zip(k,gs)) and isinstance(c,int) and c>0
                assert valid(k,gt,gs,hc,ncc),(ty,k)
            K=[tuple(k) for k,_ in law]; assert len(set(K))==len(K)
            St,IN,OUT,DEN=matrices(gs,K)
            pin,pout,den=exact_value(IN,OUT,DEN,[c for _,c in law]); num=max(pin,pout)
            if not NOUT*num<den: fails+=1
            worst.append((num*10**15//den,num,den,ty))
        worst.sort(reverse=True)
        line='kind (%d hit, %d nc) N_out=%d: %d classes, labelled %d / expected %d %s; fails %d; worst %d*%d/%d = %.6f'%(
            h,nc,NOUT,len(cl),tot,want,'OK' if tot==want else 'MISMATCH',fails,NOUT,worst[0][1],worst[0][2],NOUT*worst[0][1]/worst[0][2])
        for _,num,den,ty in worst[:2]:
            b,tt=brute(ty,hc,ncc,laws[ty]); ag= b*den==num*tt; ok&=ag
            line+=' | brute %s'%('agrees' if ag else 'DISAGREES')
        print(line,flush=True); allok&= ok and fails==0
    print('Lemma H* tables (k distinct triples, by complement = k hit triples):' if len(sys.argv)>1 else 'Lemma M* kinds:', 'CERTIFIED' if allok else 'FAILED','(%.0fs)'%(time.time()-t))
main()
