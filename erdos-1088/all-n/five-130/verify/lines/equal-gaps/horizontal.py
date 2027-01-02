# P = {0,...,5}. Three far points p,q,r above the axis, all on the same side, at less than 14 degrees from it, such that for each two of them |pq|=k and |pq'|=k' with 1<=k<k'<=5.
# Then 4 y_p y_q = k'^2-k^2, so the squares of the heights are rational, and so is (x_p-x_q)^2 = k^2-(y_p-y_q)^2 = k^2-y_p^2-y_q^2+(k'^2-k^2)/2. All 1000 choices of (k,k') are tested exactly.
# Conditions: the triples with a distance k [k'] and those that contain i and j for some equality |p-i|=|q-j| are all 14 triples. |p-i|=|q-j| means (X-(i-j))(x_p-i+x_q-j)=y_q^2-y_p^2, X=x_p-x_q,
# and both x_p-i, x_q-j are at least 14.2. Result: in every solution the three points have the same x.
import sys,itertools as I
from fractions import Fraction as F
from math import sqrt
NAP=[t for t in I.combinations(range(6),3) if t[0]+t[2]!=2*t[1]]; ALL=set(NAP)
CD={k:{t for t in NAP if any(b-a==k for a,b in I.combinations(t,2))} for k in range(1,6)}
def pairok(X,p2,q2,k,kk):         # X as a float (safe side: 1e-9 added), p2, q2 the squares of the heights
    S=set(); e=abs(float(p2-q2))/28.4+1e-9
    for i in range(6):
        for j in range(6):
            if abs(X-(i-j))<=e: S|={t for t in NAP if i in t and j in t}
    return CD[k]|S==ALL==CD[kk]|S
KK=[(k,kk) for k in range(1,6) for kk in range(k+1,6)]; tested=found=unequal=0
signs=lambda w:[sqrt(w),-sqrt(w)] if w>0 else [0.] if w==0 else []
for a,b,c in I.product(KK,repeat=3):      # a: pq, b: pr, c: qr
    tested+=1; A,B,C=[F(z[1]**2-z[0]**2,4) for z in(a,b,c)]; p,q,r=A*B/C,A*C/B,B*C/A        # squares of the heights
    x1,x2,x3=a[0]**2-(p+q-2*A),b[0]**2-(p+r-2*B),c[0]**2-(q+r-2*C)                           # squares of x_p-x_q, x_p-x_r, x_q-x_r
    if min(x1,x2,x3)<0 or (x1+x2-x3)**2!=4*x1*x2: continue
    for u in signs(x1):
        for v in signs(x2):
            if abs((u-v)**2-float(x3))<1e-6 and pairok(u,p,q,*a) and pairok(v,p,r,*b) and pairok(v-u,q,r,*c): found+=1; unequal+=not x1==x2==x3==0
print('choices',tested,', solutions',found,', with different x',unequal)
if (tested,found,unequal)!=(1000,18,0): sys.exit('NOT CLOSED')
print('CLOSED: the three points have the same x, so there are at most three such pairs')
