# True tame sets S > B = {O, p1..p4}, 1.0138 <= t < pi/3, with (H) and with three points of S within .2 of O besides O.  usage: sets_near_centre.py OUT NUMBER
import sys,math,itertools,random,numpy as np
from tame_sets import tame4,cand,Hok
def T4(S,must): # all 4-subsets containing the index set must repeat a distance
    P=np.array(S); D=abs(P[:,None]-P[None,:]); n=len(S); rest=[i for i in range(n) if i not in must]
    return all(tame4(D,tuple(must)+c) for c in itertools.combinations(rest,4-len(must)))
rnd=random.Random(9); sets=[]; cnt={}; sc=0; jc=0
ts=[1.0138+.00002+(math.pi/3-1.0138-.00004)*i/80 for i in range(81)]+[1.0239308,1.02393]
for t in ts:
    B=np.array([0]+[np.exp(1j*(2*k-3)*t/2) for k in range(4)]); G=[z for z in cand(B) if T4(list(B)+[z],(5,))]; N=[z for z in G if abs(z)<.2]
    seen=set()
    for tr in range(25):
        S=[]; o=sorted(range(len(G)),key=lambda i:(abs(G[i])>=.2 if tr%2==0 else 0,rnd.random()))
        for i in o:
            z=G[i]; P=list(B)+S+[z]
            if S and min(abs(z-w) for w in S)<1e-6: continue
            if T4(P,(len(P)-1,)) and Hok(P): S.append(z)
        key=tuple(sorted((round(z.real,6),round(z.imag,6)) for z in S))
        if key in seen: continue
        seen.add(key); n=sum(abs(z)<.2 for z in S); cnt[(n,len(S))]=cnt.get((n,len(S)),0)+1
        M=[0]+[z for z in S if abs(z)<.2]; s_=any(min(abs(abs(a-b)-abs(a-c)),abs(abs(a-b)-abs(b-c)),abs(abs(a-c)-abs(b-c)))>1e-7 for a,b,c in itertools.combinations(M,3)); sc+=s_
        A=[z for z in S if abs(z.imag)<1e-9]; jc+=any(abs(a-z)<.2 for a in A for z in S if abs(z.imag)>1e-9)
        if n>=3: sets.append('0123 %.17g %d %s\n'%(t,len(S),' '.join('%.17g %.17g'%(w.real,w.imag) for w in S)))
print('(points within .2 of O, points besides B): number of sets',dict(sorted(cnt.items())),'with a scalene triple near O',sc,'with an axis point and another point closer than .2',jc)
k=int(sys.argv[2]); open(sys.argv[1],'w').writelines(rnd.sample(sets,min(k,len(sets)))); print('sets with three points near O',len(sets),'written',min(k,len(sets)))
