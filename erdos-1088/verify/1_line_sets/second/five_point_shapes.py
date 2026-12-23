# All tame 5-sets on a line. Gaps g1..g4>0. A 4-subset with gaps x,y,z is tame iff x=y, y=z, x=z, x=y+z or z=x+y.
import itertools as I, sys
from sympy import Matrix, Rational, ilcm, igcd
def run(opts=5):
    eq=[]
    for S in I.combinations(range(5),4):
        gap=lambda i,j:[1 if i<=k<j else 0 for k in range(4)]
        x,y,z=[gap(S[i],S[i+1]) for i in range(3)]
        d=lambda a,b:tuple(p-q for p,q in zip(a,b)); s=lambda a,b:[p+q for p,q in zip(a,b)]
        eq.append([d(x,y),d(y,z),d(x,z),d(x,s(y,z)),d(z,s(x,y))][:opts])
    rays=set(); fams={}
    seen=set()
    for ch in I.product(*eq):
        k=frozenset(ch)
        if k in seen: continue
        seen.add(k)
        R,_=Matrix(sorted(k)).rref(); R=tuple(tuple(r) for r in R.tolist() if any(r))
        if len(R)==4: continue
        ns=Matrix(R).nullspace()
        if len(R)==3:
            v=list(ns[0]); L=ilcm(*[a.q for a in v]); v=[int(a*L) for a in v]; g=igcd(*v); v=[a//g for a in v]
            if all(a<0 for a in v): v=[-a for a in v]
            if all(a>0 for a in v): rays.add(tuple(v))
        else: fams[R]=ns
    return rays,fams
if __name__=="__main__":
    rays,fams=run()
    print("families (rref of gap relations, rank<=2):")
    for R in fams: print(R,[list(n) for n in fams[R]])
    sym=lambda g:g==g[::-1]
    T=set()
    for g in rays: T.add(min(g,g[::-1]))
    ns=sorted(g for g in T if not sym(g)); sy=sorted(g for g in T if sym(g))
    P=lambda g:tuple(I.accumulate((0,)+g))
    print("rigid, non-symmetric, up to reflection:",len(ns)); [print(P(g)) for g in ns]
    print("on symmetric family:",[P(g) for g in sy])
