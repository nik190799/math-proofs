# independent checker for TS1(r) certificates produced by programF.cpp.   usage: python3 checker_alt.py r cert_r.txt
# No search and no BFS: every leaf is verified directly.  Written independently of the C++ (python sets).
import sys
r=int(sys.argv[1]); T=r*(r+4)//3
leaf={}
for line in open(sys.argv[2]):
    w=line.split()
    if not w: continue
    if w[0]=='R':
        i=w.index('|'); leaf[tuple(map(int,w[1:i]))]=('R',tuple(map(int,w[i+1:])))
    else: leaf[tuple(map(int,w[1:]))]=(w[0],None)
def pairs(b):   # b: tuple b_1..b_r (0 absent)
    return {(i,i+d) for d in range(1,r+1) if b[d-1]>0 for i in range(b[d-1],r+2-d)}
def core(L,succ):
    L=set(L)
    while True:
        rem={h for h in L if not (succ[h]&L)}|{h for h in L if not any(h in succ[g] for g in L)}
        if not rem: return L
        L-=rem
def bad(b):
    P=pairs(b)
    succ={h:({h+1} if h<r else set())|{s for s in range(1,h+1) if (s,h+1) in P} for h in range(1,r+1)}
    L=core(range(1,r+1),succ)
    if 1 not in L: return False
    cls={h:h for h in L}
    def f(x):
        while cls[x]!=x: x=cls[x]
        return x
    for h in L:
        S=sorted(succ[h]&L)
        for a in range(len(S)):
            for c in range(a+1,len(S)):
                t=sorted({S[a]+1,S[c]+1,h+2})
                if all((t[i],t[j]) in P for i in range(len(t)) for j in range(i+1,len(t)) if t[j]<=r+1):
                    cls[f(S[a])]=f(S[c])
    C={h for h in L if f(h)==f(1)}
    return 1 in core(C,succ)
def runok(b,k):   # the multiset has an r-run with top <= T-1
    if len(k)!=len(b) or any(x<0 for x in k) or sum(k)==0: return False
    S={0}
    for d,(bb,kk) in enumerate(zip(b,k),1):
        if kk and bb<=0: return False
        for _ in range(kk): S={x+bb for x in S}|{x+bb+d for x in S}
    return any(all(s+i in S for i in range(r)) for s in S if s+r-1<=T-1)
cnt={'int':0,'R':0,'N':0,'X':0}; used=set()
def rec(pre):
    if pre in leaf and leaf[pre][0] in 'NX':
        used.add(pre)
        if leaf[pre][0]=='N':
            assert not bad(pre+(1,)*(r-len(pre))), pre
            cnt['N']+=1
        else:
            assert len(pre)==r; cnt['X']+=1; print("EXCEPTION (run-free? and 1-bad):",pre)
        return
    assert len(pre)<r, ("uncovered profile",pre)
    cnt['int']+=1; d=len(pre)+1
    rec(pre+(0,))
    for v in range(r+1-d,0,-1):
        q=pre+(v,)
        if q in leaf and leaf[q][0]=='R':
            used.add(q); assert runok(q,leaf[q][1]), q; cnt['R']+=1
            break      # smaller v: the same multiset gives the same sumset shifted down (monotonicity)
        rec(q)
sys.setrecursionlimit(10000); rec(())
print("r",r,"T",T,"certificate verified: internal",cnt['int'],"R-leaves",cnt['R'],"N-leaves",cnt['N'],"exceptions",cnt['X'],"unused lines",len(leaf)-len(used))
print("TS1(%d) %s"%(r,"HOLDS" if cnt['X']==0 else "FAILS at the listed profiles (need the type rule)"))
