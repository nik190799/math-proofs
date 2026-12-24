# all candidate points (a,b): two curves meet, or a >=4-condition system has an isolated solution. Certified balls.
import itertools, pickle, sys, time
from flint import fmpz_poly, acb, arb, ctx as fctx
from curves import *
fctx.prec=300
def uni(r,v):
    d=r.to_dict(); n=max(k[v] for k in d); c=[0]*(n+1)
    for k,x in d.items(): assert k[1-v]==0; c[k[v]]+=int(x)
    return fmpz_poly(c)
RC={}
def arcroots(p):
    """ balls of roots of irreducible p possibly on unit circle with argument in (0,180), i.e. imaginary part > 0"""
    k=str(p)
    if k not in RC:
        o=[]
        for r,_ in p.complex_roots():
            t=abs(r)-1
            if not t.contains(0): continue
            if r.imag<=0: continue
            assert r.imag>0
            o.append(r)
        RC[k]=o
    return RC[k]
def ev(f,a,b):
    s=acb(0)
    for (i,j),c in f.to_dict().items(): s+=int(c)*a**i*b**j
    return s
if __name__=='__main__':
    gen,cur,pts=load()
    cs=[P(k) for k in cur if k not in NOZERO and k not in SPECIAL]
    pairs={}
    for f,g in itertools.combinations(cs,2): pairs[(str(f),str(g))]=(f,g)
    fc={}
    for s,z,q in pts:
        if q[0].is_zero():
            nz=[x for x in q if not x.is_zero()]; assert nz
            q=nz+[x for x in q if x.is_zero()]
        k=str(q[0])
        if k not in fc: fc[k]=[p for p,_ in q[0].factor()[1]]
        for p in fc[k]:
            if str(p) in NOZERO or str(p) in SPECIAL: continue
            ok=[x for x in q[1:] if not x.is_zero() and not divides(p,x)]; assert ok
            for h,_ in min(ok,key=lambda x:len(x.to_dict())).factor()[1]:
                if str(h) in NOZERO or str(h) in SPECIAL: continue
                a,b=sorted([p,h],key=str); pairs[(str(a),str(b))]=(a,b)
    print('pairs',len(pairs)); t0=time.time(); pt={}; pf=set()
    for n,(f,g) in enumerate(pairs.values()):
        def rt(v): # factors of the resultant eliminating variable v
            df,dg=f.degrees()[v],g.degrees()[v]
            if df==0 and dg==0: return None
            r=f.resultant(g,['A','B'][v]) if df and dg else (f if df==0 else g)
            if r.is_zero(): raise Exception('common')
            if r.is_constant(): return []
            return [p for p,_ in uni(r,1-v).factor()[1]]
        ra=rt(1); rb=rt(0)
        if ra is None or rb is None: continue   # two curves in one variable: disjoint
        for p in ra:
            for a in arcroots(p):
                for q in rb:
                    for b in arcroots(q):
                        if not (a/b).imag>0: 
                            if (a/b).imag.contains(0): assert str(p)==str(q)
                            continue
                        if ev(f,a,b).contains(0) and ev(g,a,b).contains(0):
                            k=(str(p),str(q),arcroots(p).index(a),arcroots(q).index(b),float(a.real.mid()),float(b.real.mid()))
                            pt.setdefault(k,set()).update((str(f),str(g)))
        if n%500==0: print(n,len(pt),round(time.time()-t0),flush=True)
    print('candidate points',len(pt),time.time()-t0)
    pickle.dump({k:sorted(v) for k,v in pt.items()},open('cand.pkl','wb'))
