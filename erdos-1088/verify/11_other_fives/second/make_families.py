# Writes the 43 one-parameter families found by enumerate_fives.py (first folder; compare.py checks that both enumerations agree) in the input format of
# families.cpp, each with the closed range of t on which every arc is at most 1/2. Exact arithmetic. usage: make_families.py > families.txt   (needs ../first/strata.pkl)
import sys,pickle; sys.path.insert(0,'../first')
from fractions import Fraction as F
from math import lcm,gcd
from enumerate_fives import verts
one=pickle.load(open('../first/strata.pkl','rb'))['one']; assert len(one)==43
for n,R in enumerate(one):                         # arcs(t) = v0 + s t, integer slopes s, 0 < t < top
    v0,v1=verts(R); D=[b-a for a,b in zip(v0,v1)]; M=lcm(*[x.denominator for x in D]); s=[int(x*M) for x in D]; g=gcd(*s)
    s=[x//g for x in s]; L=lcm(*[x.denominator for x in v0]); lo,hi=F(0),F(g,M)
    for a,b in zip(v0,s):
        if b>0: hi=min(hi,(F(1,2)-a)/b)
        elif b<0: lo=max(lo,(F(1,2)-a)/b)
        else: assert a<=F(1,2)
    assert lo<hi; d=lcm(lo.denominator,hi.denominator)
    print(f'M{n}',L,*[int(sum(v0[:k],F(0))*L) for k in range(5)],*[sum(s[:k]) for k in range(5)],int(lo*d),int(hi*d),d)
