# the 43 families of the two enumerations are the same (each family is given by the arcs at its two ends, up to rotation and reflection)
import pickle,json
from fractions import Fraction as F
import sys; sys.path.insert(0,'first')
from enumerate_fives import verts
def canon(vs): return min(tuple(sorted(tuple(v[(s+r*i)%5] for i in range(5)) for v in vs)) for s in range(5) for r in (1,-1))
d=pickle.load(open('first/strata.pkl','rb')); A={canon(verts(R)) for R in d['one']}; P={canon(verts(R)) for R in d['F2']}
o=json.load(open('second/fam.json')); B={canon([[F(x) for x in v] for v in vs]) for k,vs in o if k==1}; Q={canon([[F(x) for x in v] for v in vs]) for k,vs in o if k==2}
print(len(A),len(B),'families',len(P),len(Q),'plane; IDENTICAL' if A==B and P==Q else 'DIFFERENT'); assert A==B and P==Q
