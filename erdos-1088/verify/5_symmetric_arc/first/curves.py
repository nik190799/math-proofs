# distinct off-axis, off-circle z on each curve; classify curves
import pickle, re
from names import ctx,A,B,one
def P(s): return eval(s.replace('^','**'),{'A':A,'B':B}) if not re.fullmatch(r'-?\d+',s) else one*int(s)
def divides(f,x):
    if x.is_zero(): return True
    return divmod(x,f)[1].is_zero()
def rec(f):  # f(1/A,1/B) cleared
    d=f.to_dict(); m=max(k[0] for k in d); n=max(k[1] for k in d)
    r=ctx.from_dict({(m-k[0],n-k[1]):v for k,v in d.items()})
    return r
def dedupe(L,f=None):
    dv=(lambda x: x.is_zero()) if f is None else (lambda x: divides(f,x))
    out=[]
    for s,(V,w,wb,D) in L:
        if dv(V) or dv(w-wb) : continue      # on the circle / on the axis
        if any(dv(w*o[1][3]-o[1][1]*D) for o in out): continue
        out.append((s,(V,w,wb,D)))
    return out
NOZERO={'A','B','A - 1','B - 1','A - B','A + 1','B + 1','A*B - 1','A*B + 1','A^2 + B','A + B^2','A^3 - B','A^2 - B','A^3*B - 1','A*B^3 - 1','A^2*B - 1','A*B^2 - 1','A^2 + A + 1','B^2 + B + 1'}
SPECIAL={'A - B^2','A - B^3'}
def load():
    gen,cur,pts=pickle.load(open('names.pkl','rb'))
    Z=lambda z: tuple(P(x) for x in z)
    gen=[(s,Z(z)) for s,z in gen]; cur={k:[(s,Z(z)) for s,z in v] for k,v in cur.items()}
    pts=[(s,Z(z),[P(x) for x in q]) for s,z,q in pts]
    return gen,cur,pts
if __name__=='__main__':
    gen,cur,pts=load()
    g=dedupe(gen); print('generic distinct',len(g)); [print('  ',s,z[1],'/',z[3]) for s,z in g]
    n=0; tot={}
    for k,v in cur.items():
        if k in NOZERO or k in SPECIAL: continue
        f=P(k); r=rec(f); sr=(r-f).is_zero() or (r+f).is_zero()
        d=dedupe(g+v,f); tot[k]=(len(d)-len(g),sr)
    import collections
    print('curves',len(tot)); print(collections.Counter(tot.values()))
    for k,v in tot.items():
        if v[0]>2 and v[1] or v[0]<0: print(v,k)
