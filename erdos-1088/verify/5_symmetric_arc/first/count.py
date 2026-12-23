# number of distinct off-axis, off-circle z at each candidate point
import pickle, sys, time, collections, math
import cand
from cand import *
PREC=int(sys.argv[1]) if len(sys.argv)>1 else 400
fctx.prec=PREC
gen,cur,pts=load(); X=pickle.load(open('cand.pkl','rb'))
cs=[(P(k),v) for k,v in cur.items() if k not in NOZERO]
# point systems without (zero set, z) duplicates
PS={}
for s,z,q in pts: PS.setdefault((tuple(sorted(str(x) for x in q)),str(z[1]),str(z[3])),(s,z,q))
PS=list(PS.values())
def polyuni(s):
    x=sympoly(s); return x
def sympoly(s):
    import re
    c=collections.Counter()
    for t in re.findall(r'[+-]?[^+-]+',s.replace(' ','').replace('(','').replace(')','').replace('+-','-')):
        m=re.fullmatch(r'([+-]?)(\d*)\*?(x(?:\^(\d+))?)?',t); assert m,t
        co=int(m[2]) if m[2] else 1
        if m[1]=='-': co=-co
        c[int(m[4] or 1) if m[3] else 0]+=co
    return fmpz_poly([c[i] for i in range(max(c)+1)])
def cands():
    R={}
    def near(p,s):
        rs=R.setdefault(p,arcroots(sympoly(p)))
        return min(rs,key=lambda r:abs(float(r.real.mid())-float(s)))
    seen=set()
    for (p,q,i,j,ra,rb) in X:
        a,b=near(p,ra),near(q,rb); k=(p,q,str(a),str(b)); assert k not in seen; seen.add(k)   # injective => right roots
        yield (p,q),a,b
def cnt(a,b,verbose=False):
    pa=[acb(1)];pb=[acb(1)]
    for i in range(40): pa.append(pa[-1]*a); pb.append(pb[-1]*b)
    e=lambda f: sum((int(c)*pa[i]*pb[j] for (i,j),c in f.to_dict().items()),acb(0))
    special=[k for k in SPECIAL if e(P(k)).contains(0)]
    if special: return special,0,[]
    L=[];nc=0
    for f,v in cs:
        if e(f).contains(0): L+=v; nc+=1
    for s,z,q in PS:
        if all(e(x).contains(0) for x in q): L.append((s,z))
    out=[];on=0
    seen=set()
    for s,(V,w,wb,D) in L:
        k=(str(w),str(D))
        if k in seen: continue
        seen.add(k)
        d=e(D); assert not d.contains(0)
        if e(V).contains(0) or e(w-wb).contains(0): continue
        zz=e(w)/d
        if any((zz-o).contains(0) for o,_ in out): continue
        out.append((zz,s))
    return special,nc,out
if __name__=='__main__':
    t0=time.time(); H=collections.Counter(); top=[]; ns=0; dg=0
    for k,a,b in cands():
        sp,nc,out=cnt(a,b)
        if sp: ns+=1; continue
        dg=max(dg,sympoly(k[0]).degree(),sympoly(k[1]).degree())
        H[len(out)]+=1
        A0,B0=[math.degrees(math.atan2(float(x.imag.mid()),float(x.real.mid()))) for x in (a,b)]
        top.append((len(out),nc,round(A0,6),round(B0,6)))
    top.sort(reverse=True); print('on special curves',ns,'hist',sorted(H.items()),'max deg',dg,time.time()-t0)
    for t in top[:15]: print(t)
