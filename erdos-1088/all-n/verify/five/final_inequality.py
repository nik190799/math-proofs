# Section 5.5 in exact rational arithmetic: for N = 167 points, at most 6 on a line and at most 22 on a circle, the bounds for i and d give
# 4.8703 i + 4.0025 d < 1 for every alpha = T/C(N,2) in [0,6] and every number tri >= 0 of equilateral triangles.
# Every quantity is a polynomial in alpha of degree at most 2, given by its three coefficients; the coefficient of tri is kept apart.
from fractions import Fraction as F
import sys
def need(c,m):
    if not c: sys.exit('NOT CLOSED: '+m)
def add(*a): return [sum((F(p[i]) for p in a if i<len(p)),F(0)) for i in range(3)]
def mul(k,p): return [F(k)*x for x in p]
LAM,MU=F(48703,10000),F(40025,10000); LINE,CIRC=6,22
def bound(N,h,s0=14):
    M=N-1; C=F(N*M,2); T=[0,C]; W2=[2*C,2*C]; W3=[2*C,4*C,2*C]                          # W3: the bound of Lemma 18 at Y=(N-1)(alpha+1)
    need(CIRC<=h and 2*h<=M and h<=M-CIRC and LINE+1<=F(N,8),'conditions')               # for the bound g(s), 2<=s<=2*CIRC, and for the monotonicity in Y
    g=lambda s:2*(h-F(s,2))**2/((M-s)*F(M)); c=(2*(h-F(s0,2))*(M-s0)-2*(h-F(s0,2))**2)/F((M-s0)**2*M)     # c=-g'(s0)
    need(0<c<1 and all(g(s)>=g(s0)-c*(s-s0) for s in range(2,2*CIRC+1)),'tangent'); e=g(s0)+c*s0
    X=[C*(F(N,4)-F(1,2)),C*(F(N,4)-1)]                                                   # equal disjoint pairs, at the largest Y
    V=add(mul(F(1,2),W3),mul(-F(5,4),W2),[F(3,2)*C]); Vtri=-3*(CIRC-1)
    B=add(mul(4*(h-F(CIRC+1,3))/M,T),mul(4*e,T),mul(-2*c,W3),mul(-2*(LINE-1)*c,W2)); Btri=-12*e
    i=mul(F(1,N**3),add([N+3*N*(M-2*h)],mul(6,T))); itri=F(-12,N**3); out=[]
    for lo,hi,K in ((F(0),F(3),[0]),(F(3),F(LINE),[C*F(7,4),-C*F(9,4),C*F(9,16)])):       # K >= 0, or K >= C((9/8)(alpha-2)^2-1)/2
        Q=add(X,mul(-1,V),mul(-1,K),[F(5,2)*C]); d=mul(F(1,N**4),add(mul(24,Q),[12*N*h*(h-1)+6*N*h],mul(-6,B)))
        tri=LAM*itri+MU*(-24*Vtri-6*Btri)/F(N**4); need(tri<0,'equilateral triangles')
        v=add(mul(LAM,i),mul(MU,d)); f=lambda x:v[0]+v[1]*x+v[2]*x*x; pts=[lo,hi]
        if v[2]<0 and lo<-v[1]/(2*v[2])<hi: pts.append(-v[1]/(2*v[2]))
        x=max(pts,key=f); out.append((f(x),x)); at=lambda p:float(p[0]+p[1]*x+p[2]*x*x)
        print('N %d h %d, %s<=alpha<=%s: %.6f %+.6f alpha %+.6f alpha^2; largest value %.6f at alpha=%s, there i<=%.6f d<=%.6f'%(N,h,lo,hi,*map(float,v),f(x),x,at(i),at(d)))
    return max(out)
if __name__=='__main__':
    v,x=bound(167,58); need(v<1,'value'); print('for comparison, not used:'); bound(166,58)
    print('CLOSED: 4.8703 i + 4.0025 d <= %.6f < 1 for N=167'%float(v+F(1,2*10**6)))
