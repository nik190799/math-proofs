# Level-2 extensions for (gamma): for a base class (types on 15 pts; cols 0..h-1 hit family H, h..h+nc-1 nc family N),
# enumerate all extension families E (x's other-side tails: ne3 distinct triples, plus nq pairs) with excess(H u E) <= cap,
# return canonical full systems. Column families: 0 = H, 1 = N, 2 = E triples, 3 = Q pair.
import itertools
from collections import Counter
from gl15 import fam_perms, apply, M
def sets_of(ty,k):
    pts=list(ty)+[0]*(M-len(ty))
    return [frozenset(i for i in range(M) if pts[i]>>c&1) for c in range(k)]
def excess(fam):
    c=Counter(u for s in fam for u in s); return sum(v-1 for v in c.values() if v>1)
def types_from_sets(sets):
    t=[0]*M
    for c,s in enumerate(sets):
        for u in s: t[u]|=1<<c
    return tuple(sorted(x for x in t if x))
def extensions(ty,h,nc,ne3,nq,cap):
    S=sets_of(ty,h+nc); H=S[:h]; N=S[h:]
    fam=[0]*h+[1]*nc+[2]*ne3+[3]*nq; perms=fam_perms(fam,len(fam))
    T3=[frozenset(c) for c in itertools.combinations(range(M),3)]
    T2=[frozenset(c) for c in itertools.combinations(range(M),2)]
    out=set(); cnt=0
    def rec(cur,start,left):
        nonlocal cnt
        if left==0:
            for Qs in (itertools.combinations(T2,nq) if nq else [()]):
                full=list(H)+list(N)+list(cur)+list(Qs)
                if excess(list(H)+list(cur)+list(Qs))>cap: continue
                cnt+=1
                out.add(min(apply(types_from_sets(full),p) for p in perms))
            return
        for i in range(start,len(T3)):
            t=T3[i]
            if excess(list(H)+list(cur)+[t])>cap: continue
            rec(cur+[t],i+1,left-1)
    rec([],0,ne3)
    return sorted(out),cnt,fam
