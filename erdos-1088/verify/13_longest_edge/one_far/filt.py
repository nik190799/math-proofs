# exact filter of pattern files. usage filt.py in out maxsec  : drops a pattern if refute() proves it impossible: N alone, or N+x, or hull rule
import sys,itertools as I,time,collections,numpy as np
from ceg import refute,cls,SG
def parse(l):
    s,t=l.split(); n=len(s); c=[[None]*(n+1) for _ in range(n+1)]; q=0
    if t!='-':
        for b in range(1,n):
            for a in range(b): c[a][b]=c[b][a]=int(ord(t[q])-48); q+=1
    for i in range(n): c[i][n]=c[n][i]=100+int(s[i])
    return s,n,c
def hull(s,n,c):
    """x in conv N: (i) three points B of one class (they are on a circle about x, so not collinear) with sum_{a in A}|ba|^2 formally equal: x = centroid of A."""
    by=collections.defaultdict(list)
    for i,k in enumerate(s): by[k].append(i)
    for B in by.values():
        if len(B)<3: continue
        for k in range(1,n+1):
            for A in I.combinations(range(n),k):
                m=[tuple(sorted(c[b][a] if a!=b else -1 for a in A)) for b in B]
                if m[0]==m[1]==m[2]: return True
    return False
def E(pts,c):
    h={}
    for a,b in I.combinations(range(len(pts)),2): h.setdefault(c[pts[a]][pts[b]],[]).append((a,b))
    return [(e[0],x) for e in h.values() for x in e[1:]],[e[0] for e in h.values()],h
NQ=0
if __name__=='__main__':
    t0=time.time(); H=collections.Counter(); out=[]; mx=float(sys.argv[3]); to=float(sys.argv[4]) if len(sys.argv)>4 else 3
    for l in open(sys.argv[1]).read().split('\n'):
        if not l: continue
        s,n,c=parse(l)
        if time.time()-t0>mx: H['skipped']+=1; out.append(l); continue
        if hull(s,n,c): H['hull']+=1; continue
        r=None; eq,rp,_=E(range(n),c); a=refute(n,eq,to=to)
        if a: H['N']+=1; continue
        eq2,rp2,_=E(range(n+1),c); b=refute(n+1,eq2,to=to)
        if b: H['N+x']+=1; continue
        if NQ and len(rp)<=7:
            b2=refute(n,eq,list(I.combinations(rp,2)),to=to)
            if b2: H['N neq']+=1; continue
        H['kept'+('/time' if a is None or b is None else '')]+=1; out.append(l)
    open(sys.argv[2],'w').write('\n'.join(out)+'\n'); print(sys.argv[1],dict(H),'sing',SG.calls,'%.0fs of %.0fs'%(SG.t,time.time()-t0),flush=True)
