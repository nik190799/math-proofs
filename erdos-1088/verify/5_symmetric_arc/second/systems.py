# Points at angles -a,-b,0,b,a. Coordinates s=tan(a/2), t=tan(b/2), 0<t<s<1; unknowns (U,x,y), U=x^2+y^2+1.
# Lists the minimal systems of conditions.
import itertools, pickle, sys, time
from flint import fmpz_mpoly_ctx, Ordering
ctx=fmpz_mpoly_ctx.get(('s','t'),Ordering.lex); S,T=ctx.gens(); one=ctx.constant(1); zero=ctx.constant(0)
P=1+S*S; Q=1+T*T; PQ=P*Q
# everything times PQ
ca=(1-S*S)*Q; sa=2*S*Q; cb=(1-T*T)*P; sb=2*T*P
def dbl(c2): return c2
cc=(1-S*S)*(1-T*T); ss=4*S*T
C=[ca,cb,PQ,cb,ca]; Sg=[-sa,-sb,zero,sb,sa]          # points -a,-b,0,b,a, times PQ
# chord^2=2-2cos(diff), scaled by PQ^2  -> use common scale PQ^2 for constants
cosd={'b':cb*PQ,'a':ca*PQ,'a-b':(cc+ss)*PQ,'a+b':(cc-ss)*PQ,'2b':2*cb*cb-PQ*PQ,'2a':2*ca*ca-PQ*PQ}
d2={k:2*PQ*PQ-2*v for k,v in cosd.items()}
lab={(0,1):'a-b',(0,2):'a',(0,3):'a+b',(0,4):'2a',(1,2):'b',(1,3):'2b',(1,4):'a+b',(2,3):'b',(2,4):'a',(3,4):'a-b'}
def triples(sub={}):
    out=[]
    for tr in itertools.combinations(range(5),3):
        L=[sub.get(lab[p],lab[p]) for p in itertools.combinations(tr,2)]
        if len(set(L))==3: out.append((tr,frozenset(L)))
    return out
AX=[(1,3),(0,4)]
def systems(sub={},bis_groups=None):
    """minimal (bis,f). bis = tuple of pairs lying on the same line"""
    TR=triples(sub)
    if bis_groups is None: bis_groups=[(p,) for p in itertools.combinations(range(5),2) if p not in AX]
    labs=sorted(set(sub.get(v,v) for v in lab.values()))
    rad=[[None]+sorted({d for tr,L in TR if i in tr for d in L}) for i in range(5)]
    def covers(bg,f):
        for tr,L in TR:
            if bg and any(set(p)<=set(tr) for p in bg): continue
            if any(f[i] in L for i in tr if f[i]): continue
            return False
        return True
    res=[]
    for bg in [None]+list(bis_groups):
        for f in itertools.product(*rad):
            if bg and any(f[i] and f[j] and f[i]!=f[j] for i,j in bg): continue
            if not covers(bg,f): continue
            if bg and covers(None,f): continue
            if any(f[i] and covers(bg,f[:i]+(None,)+f[i+1:]) for i in range(5)): continue
            res.append((bg,f))
    return res
def rows(sys_):
    bg,f=sys_; R=[]
    if bg:
        i,j=bg[0]; R.append((zero,C[i]-C[j],Sg[i]-Sg[j],zero,('B',i,j)))
    for i in range(5):
        if f[i]: R.append((PQ*PQ,-2*C[i]*PQ,-2*Sg[i]*PQ,d2[f[i]],('C',i,f[i])))
    return R
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
if __name__=='__main__':
    sy=systems(); from collections import Counter
    print(len(triples()),'scalene triples;',len(sy),'minimal systems')
    print(Counter((sum(x is not None for x in f)+(bg is not None), bg is not None) for bg,f in sy))
    print('bis(i,j) with both circles i,j:',sum(1 for bg,f in sy if bg and all(f[i] for i in bg[0])))
    pickle.dump(sy,open('sys.pkl','wb'))
