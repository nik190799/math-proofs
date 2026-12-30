# Lemma 24: 6-free sets with N points on a line whose first p points K are 5-free (p=9,10,11), first p+1 not. Exact integers. Usage: line18.py list [N]
import sys
from itertools import combinations as Co
N=int(sys.argv[2]) if len(sys.argv)>2 else 18
KS=[tuple(map(int,l.split()[1:])) for l in open(sys.argv[1]) if l[0]=='Z']
KS=[k for k in KS if len(k)>=9]; from collections import Counter
cnt=Counter(map(len,KS)); assert cnt=={9:55,10:9,11:1}
def good(s):
    seen=set()
    for a,b in Co(s,2):
        d=abs(a-b)
        if d in seen: return False
        seen.add(d)
    return True
def killers(A,y): # is A+y (y>max A) bad?
    return not good(A+(y,))
best=0; maxc=0; ngen=0; nsp=0; found=[]
for K0 in KS:
  for K in {K0,tuple(K0[-1]-a for a in reversed(K0))}:
    p=len(K); need=N-p-1; G=[B for B in Co(K,4) if good(B)]; assert G
    D=lambda B:{b-a for a,b in Co(B,2)}
    # y = x+d (d in D(B)), y = 2x-c (c in B), y = const (a+d), for every good B, x generic
    sD=set.intersection(*[D(B) for B in G]); sB=set.intersection(*[set(B) for B in G]); sM=set.intersection(*[{a+d for a in B for d in D(B)} for B in G])
    gen=len(sD)+len(sB)+len([m for m in sM if m>K[-1]]); ngen=max(ngen,gen)
    assert gen<need
    # special x, doubled coordinates
    Dk=D(K); M={a+d for a in K for d in Dk}
    Z={2*m for m in M}|{2*(m-d) for m in M for d in Dk}|{m+c for m in M for c in K}
    K2=tuple(2*a for a in K); G2=[tuple(2*a for a in B) for B in G]
    for x in sorted(Z):
        if x<=K2[-1]: continue
        A=[B+(x,) for B in G2 if good(B+(x,))]
        if p<=10 and not A: pass
        if not A: continue                 # K+x 5-free: excluded because p is maximal
        nsp+=1
        A0=A[0]; DA=D(A0); Y=[y for y in {a+d for a in A0 for d in DA} if y>x and all(killers(B,y) for B in A[1:])]
        maxc=max(maxc,len(Y))
        if len(Y)<need: continue
        Y.sort()
        def dfs(S,i,k):
            global best
            if len(S)>best: best=len(S)
            if k==0:
                found.append(S); return
            for j in range(i,len(Y)-k+1):
                y=Y[j]
                if all(killers(B,y) for B in Co(S,5) if good(B)): dfs(S+(y,),j+1,k-1)
        dfs(K2+(x,),0,need)
print("N",N,"sets K",len(KS),"special (K,x)",nsp,"max generic positions",ngen,"max candidates y",maxc,"found",len(found),found[:3],"largest reached",best)
print("CLOSED" if not found else "EXAMPLES EXIST"); sys.exit(1 if found and len(sys.argv)<4 else 0) # with a third argument examples are expected
