# Census of setups: columns = triples on a 16-point set U; fam[c] = family id of column c.
# A setup up to renaming points = sorted tuple of point types (bitmask of columns containing the point), nonempty only.
# Triples in the same family must be distinct. Classes = orbits under the given column-permutation group.
import itertools
from collections import Counter
M=16
def apply(types,p):  # p[c] = new index of column c
    return tuple(sorted(sum(1<<p[c] for c in range(len(p)) if (t>>c)&1) for t in types))
def fam_perms(fam,k):
    cols=list(range(k)); groups={}
    for c in cols: groups.setdefault(fam[c],[]).append(c)
    gl=list(groups.values()); out=[]
    for prod in itertools.product(*[itertools.permutations(g) for g in gl]):
        p=[0]*k
        for g,pg in zip(gl,prod):
            for a,b in zip(g,pg): p[a]=b
        out.append(p)
    return out
def extend(types,c):
    cnt=sorted(Counter(types).items()); res=[]
    def rec(i,left,chosen):
        if i==len(cnt):
            t=3-left
            fresh=left
            if len(types)+fresh>M: return
            new=[]
            for (ty,n),k in zip(cnt,chosen): new+= [ty|(1<<c)]*k+[ty]*(n-k)
            new+=[1<<c]*fresh
            res.append(tuple(sorted(new))); return
        ty,n=cnt[i]
        for k in range(0,min(n,left)+1): rec(i+1,left-k,chosen+[k])
    rec(0,3,[]); return res
def distinct_ok(types,fam,c):
    for d in range(c):
        if fam[d]==fam[c] and sum(1 for t in types if (t>>c)&1 and (t>>d)&1)==3: return False
    return True
def census(fam,final_perms):
    ncol=len(fam); states={()}
    for c in range(ncol):
        perms=fam_perms(fam,c+1); new=set()
        for s in states:
            for e in extend(s,c):
                if not distinct_ok(e,fam,c): continue
                new.add(min(apply(e,p) for p in perms))
        states=new
    return sorted({min(apply(s,p) for p in final_perms) for s in states})
def H_group():
    ps=fam_perms([0,0,0,1,1,1],6); return ps+[[ (q+3)%6 for q in p] for p in ps]
def M_group():
    return fam_perms([0,0,1,1,1],5)
if __name__=='__main__':
    import time;t=time.time()
    cm=census([0,0,1,1,1],M_group()); print('M2 (2 hit + 3 nc):',len(cm),'classes %.1fs'%(time.time()-t),flush=True)
    ch=census([0,0,0,1,1,1],H_group()); print('H (3 hit + 3 hit):',len(ch),'classes %.1fs'%(time.time()-t),flush=True)
