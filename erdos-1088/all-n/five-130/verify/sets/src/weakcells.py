import sys,os;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)));import near;from fractions import Fraction as F
# charts needed: 1000+2m for half integers m that are not of Lemma 1 and have an open cell of N within 1/16
import sys
AA=[F(c) for c in os.path.basename(sys.argv[1]).split('.')[1]] # file name N.<set>.cells
st={float(x) for x in sys.argv[2].split(',')};S=set()
for l in open(sys.argv[1]):
    a=[float(x) for x in l.split()[1:]];m=round(a[0]+a[1])
    if m/2 not in st and not near.onecircle(AA,F(m,2)) and all((x-m/2)**2+a[3]**2<1/64-1e-9 for x in a[:2]):S.add(m)
print(*[1000+m for m in sorted(S)])
