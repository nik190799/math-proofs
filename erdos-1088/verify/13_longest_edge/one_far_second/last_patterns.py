# Lemma 34, second program: the patterns of the sizes (3,3,2) that search.py leaves.   python3 last_patterns.py WORK
# Points 0,1,2 / 3,4,5 / 6,7 = classes of z.  Every pattern left is checked to contain the equalities
#   |04|=|24|=|13|=|15|=|16|=|17|=|46|=|47| (= 1),  |01|=|12|,  |34|=|45|.
# So 1, 4 and z lie on the bisector of 0 and 2 and on the bisector of 3 and 5: one line.  Coordinates: 1=(0,0), 4=(g,0), z=(w,0), 0<g<2,
#   0 = 4+(ca,sa), 2 its mirror image, 3=(cb,sb), 5 its mirror image, {6,7} = (g/2, +-h), h^2 = 1-g^2/4.
# |z0|=|z1| gives ca=A/Ad, |z3|=|z4| gives cb=B/Bd (g=w would mean z=4, w=0 would mean z=1).  z far: |z1|, |z4| exceed 1 and g.
# Everything below is exact: polynomial identities over Z, and certified isolation of the roots of polynomials in one variable (FLINT).
import sys, pickle, itertools as it
from fractions import Fraction as Fr
from flint import fmpz_mpoly_ctx, Ordering, fmpq_poly
R=fmpz_mpoly_ctx.get(['g','w'],Ordering.lex); g,w=R.gens(); one=R.constant(1)
A=g*(2*w-g)-1; Ad=2*(g-w); B=g*(2*w-g)+1; Bd=2*w
def factors(p): return {str(f) for f,_ in p.factor()[1]}
x=fmpq_poly([0,1])
def sub(P,n,d):            # P(g, n/d) * d^deg as a polynomial in g
    D=P.degrees()[1]; s=fmpq_poly([0])
    for m,c in P.to_dict().items(): s+=int(c)*x**int(m[0])*n**int(m[1])*d**int(D-m[1])
    return s
def norealroot(P,hi):      # no root in the open interval (0,hi)
    assert P!=0
    for z,_ in P.numer().complex_roots():
        if z.imag==0 and not (z.real<=0) and not (z.real>=hi): return False
    return True
# Type I: |0a|=g for a in {6,7}; b is the other one.  |0-(g/2,s h)|^2 = 2+g ca-2 s h sa = g^2, so (2-g^2+g ca)^2 = (4-g^2)(1-ca^2).
F=((2-g*g)*Ad+g*A)**2-(4-g*g)*(Ad**2-A**2)
f1=g*g-g*w-1; f2=2*g*g-3*g*w+1
print('type I  factors',sorted(factors(F)))
assert factors(F)<={str(q*s) for q in (g-1,g+1,g,f1,f2) for s in (1,-1)}
#  g=1: ca=-1, so 0=2.
assert A.compose(one,w)==-Ad.compose(one,w)
#  g^2-gw-1=0: cb=g/2, so 3 is 6 or 7.
assert sub(2*B-g*Bd,x*x-1,x)==0
#  2g^2-3gw+1=0: w=(2g^2+1)/(3g), ca=g/2, |0a|=g gives 0=(3g/2, s h), and |0b|^2 = g^2+4h^2 = 4.  w-g=(1-g^2)/(3g).
#  far: |w-g|>g.  g>1 would give g^2-1>3g^2; so g<1, and |w-g|>1 gives g^2+3g-1<0, g<31/100.
W=(2*x*x+1,3*x); assert sub(2*A-g*Ad,*W)==0
hi=Fr(31,100); assert hi**2+3*hi-1>0
num=x*(x*x+5); den=2*(2*x*x+1); assert sub(B,*W)*den==num*sub(Bd,*W)      # cb=num/den
#  |0-(cb,+-sb)|^2 = 2g^2+2-3g cb -+ 2 h sb = t   =>  E1(t)=0;   |(g/2,+-h)-(cb,+-sb)|^2 = 2-g cb -+ 2 h sb = t   =>  E2(t)=0
def E1(t): return (4-x*x)*(den*den-num*num)-((2*x*x+2-t)*den-3*x*num)**2
def E2(t): return (4-x*x)*(den*den-num*num)-((2-t)*den-x*num)**2
from flint import fmpq
hiq=fmpq(31,100); four=fmpq_poly([4])
no05=norealroot(E1(four),hiq); no37=norealroot(E2(x*x),hiq)
print('type I  |03| or |05| = 2 impossible:',no05,'   |a3|, |a5|, |b3| or |b5| = g impossible:',no37)
# Type II: |01|=|34|: g^2+1+2g ca = g^2+1-2g cb, ca+cb=0.
F3=A*Bd+B*Ad
print('type II factors',sorted(factors(F3)))
assert factors(F3)<={str(q*s) for q in (g-1,g+1,g,2*w-g,g-2*w) for s in (1,-1)}     # g=1: 0=2.   w=g/2: |z1|=g/2, z not far.
def reason(v):
    c=dict(zip(it.combinations(range(8),2),v)); G=c[1,4]
    if len({c[e] for e in [(0,4),(2,4),(1,3),(1,5),(1,6),(1,7),(4,6),(4,7)]})>1 or c[0,1]!=c[1,2] or c[3,4]!=c[4,5]: return None
    if c[0,1]==c[3,4]: return 'type II'
    for a,b in ((6,7),(7,6)):
        if c[0,a]!=G: continue
        if no05 and c[0,b] in (c[0,3],c[0,5]): return 'type I, |03| or |05| = |0b| = 2'
        if no37 and G in (c[3,6],c[3,7],c[5,6],c[5,7]): return 'type I, a distance from 3 or 5 to 6 or 7 equals g'
    return None
if __name__=='__main__':
    res=pickle.load(open(sys.argv[1]+'/lemmas.pkl','rb'))[2]; bad=0; n=0
    for sz,L in res.items():
        for v in L:
            n+=1; r=reason(v) if sz==(3,3,2) else None; bad+=r is None; print(sz,v,'impossible:' if r else 'NOT REFUTED',r or '')
    # control: with one equality removed or changed the criterion must not apply
    if res[3,3,2]:
        v=list(res[3,3,2][0]); v[3]=99; c=reason(v) is None; print('control: pattern with |04| changed is not refuted:',c); bad+=not c
    print('RESULT last patterns:',n,'patterns, not refuted',bad); sys.exit(bad>0)
