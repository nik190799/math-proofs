# Second program for the table: recursion of Lemmas 6, 7, 8 in numpy, all bounds inflated by 1e-12 relative.
# T: Lemma 5 (a) with the line cap, exact, or (without a cap) Tmax of every_n.py.
import numpy as np, sys
from math import comb,sqrt
E=1+1e-12
def run(N,n,L,cells,keep):
    h=N//2; M=comb(N,2)//h; T=TT[n,N]
    T=min(T*E,comb(N,3)); Q=(N*(2*T+N*(N-1))/8-N*(N-1)/4-T)*E
    k2=3*T/comb(N,2)*E; b=4*Q/(comb(N,3)-T)*E; k3=(3*k2+b)*E
    if k2>=N-2 or k3>=N-3: return False
    K=np.array([k3]);B=np.array([min(b,k3)])
    for k in range(4,n):
        D=N-k+1
        if K.max()>=D: return False
        V=np.where(2*B<K,B*(K-B),K*K/4)*E; g=np.linspace(0,3.0,cells+1)
        lo=np.outer(np.sqrt(V),g); hi=lo[:,1:]*E
        X=np.empty_like(lo); VV=V[:,None]; X[:,:-1]=2*hi*VV/(hi+np.sqrt(hi*hi+4*VV))*E; X[:,-1]=V
        KK=K[:,None]; t=np.minimum(lo,D-KK)/E; K1=(KK-t*t/(D-KK)/E)*E; f=k/(k-3)
        bn=f*(B[:,None]+X/(D-KK))*E*E; kn=np.minimum((k*K1+bn)/(k-2),f*K1)*E; bn=np.minimum(bn,kn)
        kn=kn.ravel();bn=bn.ravel(); o=np.lexsort((-bn,-kn)); kn=kn[o];bn=bn[o]
        m=np.maximum.accumulate(bn); keepi=np.r_[True,bn[1:]>m[:-1]]; kn=kn[keepi];bn=bn[keepi]
        if len(kn)>keep:
            c=np.linspace(0,len(kn),keep+1).astype(int); kn=kn[c[:-1]];bn=bn[c[1:]-1]
        K,B=kn,bn
        if K.max()>=N-k: return False
    return True
sys.argv=['x','./rec']; sys.path.insert(0,'v/every-n'); from every_n import Tmax
import re
want=eval(re.search(r'want=(\{.*?\})',open('v/table/table.py').read())[1]); TT={}; bad=0
for n,(N,L) in want.items():
    for k in (N-1,N): TT[n,k]=(k//2)*L*(comb(k,2)//(k//2)) if L else Tmax(k)
    r=[run(k,n,None,1200,800) for k in (N-1,N)]; print(n,N,L,"N closes" if r[1] else "NOT CLOSED","; N-1 closes" if r[0] else "; N-1 does not"); bad+=not r[1]
print("CLOSED: second table" if not bad else "NOT CLOSED"); sys.exit(bad>0)
