# Theorem S' arithmetic: covA closed case bounds + (beta-1)(r-1) <= T + n - r, all 2<=n<=(r+3)/2.
from fractions import Fraction as Fr
def T(r): return r*(r+4)//3
def worst(r,beta,exact_T=True):
    w=None
    for n in range(2,(r+3)//2+1):
        b=[Fr(n,2)*(r+1)+r, (Fr(n,2)+1)*(r+1)+r, (n-1)*(r+3-n)+r, (n-1)*(r+2-n)+Fr((n+1)**2,4)+r]
        tg=(T(r) if exact_T else Fr(r*r+4*r-2,3))+n-r
        s=tg-max(b)-(beta-1)*(r-1)
        if w is None or s<w: w=s
    return w
for beta in (2,3,4):
    last=None
    for r in range(16,4001):
        if worst(r,beta,False)<0: last=r
    lastT=None
    for r in range(16,4001):
        if worst(r,beta,True)<0: lastT=r
    print("beta",beta,"last failing r (T lower bound):",last," (exact T):",lastT)
