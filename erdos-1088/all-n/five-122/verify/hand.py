# Exact checks for the parts of Section 4 that are proved by hand: the identities behind the displayed equations (as polynomials in free step vectors),
# and the one-variable polynomial inequalities (Sturm sequences). Last line "ALL OK" and exit code 0 only if everything holds.
import sys,sympy as sp
c=sp.symbols('c');X=sp.symbols('x0:6');Y=sp.symbols('y0:6');ok=[]
d=lambda a,b:X[a]*X[b]+Y[a]*Y[b]
N=lambda a:d(a,a)
S=lambda i,j:sum(d(a,b) for a in range(i,j) for b in range(i,j))      # squared distance of the points i<j
D=lambda i,j,k,l:S(i,j)-S(k,l)
def zero(name,e): r=sp.expand(e)==0;ok.append(r);print(name,r)
def pos(name,p,a,b):                                                   # p>0 on [a,b]
    p=sp.Poly(sp.expand(p),c);a,b=sp.Rational(a),sp.Rational(b);r=bool(p.eval(a)>0 and p.count_roots(a,b)==0);ok.append(r);print(name,'> 0 on [%s, %s]'%(a,b),r)
zero('pattern 6, 04=15 minus 03=35',(D(0,4,1,5)-D(0,3,3,5))-(2*d(0,3)-2*d(1,2)-2*d(1,4)-2*d(2,4)-N(2)-N(1)+N(3)))
zero('pattern 4, (ii)',D(0,2,2,5)-(N(0)+N(1)-N(2)-N(4)+2*d(0,1)-N(3)-2*d(2,3)-2*d(3,4)-2*d(2,4)))
zero('pattern 4, (i)',D(0,3,1,4)-D(0,2,2,5)-(2*d(0,2)+2*d(3,4)+2*d(2,4)-2*d(1,3)+N(4)-N(1)+N(2)))
zero('pattern 34, (1)',D(0,2,2,4)-(N(0)+N(1)-N(2)-N(3)+2*d(0,1)-2*d(2,3)))
zero('pattern 34, (2)',D(0,3,1,5)-D(0,2,2,4)-(N(2)+2*d(0,2)-N(1)-N(4)-2*(d(1,3)+d(1,4)+d(2,4)+d(3,4))))
zero('pattern 43, 25=36 minus 24=35',D(2,5,3,6)-D(2,4,3,5)-(N(4)+2*d(2,4)+2*d(3,4)-N(5)-2*d(3,5)-2*d(4,5)))
zero('pattern 39, dot products',D(0,3,1,4)-D(0,2,2,4)-(N(2)-N(1)+2*d(0,2)-2*d(1,3)))
s2=1-c**2;e=2*c**2-1;R=lambda w2,b:4*(w2+1+2*b)                        # right side of (*) squared; b=W.v3
pos('43, case A, variable k^2',(12*c-1)**2-64*c+4-16*c,'671/1000',1)
pos('43, case A, variable k^2',(16*c-1)**2-64*c+4-32*c,'1/2','3/4')
pos('43, case B',(2*(1+c-2*s2)+3+4*c)**2-R((2+2*c)**2-0,c-2*s2),'78/100',1)
a,b=e,e*c+(2+2*c)*s2
pos('43, case C-',(2*a+2*b+(1+2*c)**2-2)**2-R(4*(1+c)**2,2*c*a-b),'9/10',1)
pos('43, case C-: minus v2.v3, so c>.9',-(e*c-(2+2*c)*s2),'7/10','9/10')
b=4*c**3-3*c;pos('43, case C+, c>=.92',(2*a+2*b+(1+2*c)**2-2)**2-R(8*c**2*(1+c),2*c*a-b),'92/100',1)
m2=8*c**2*(1+c)*s2;A=4*m2+((1+2*c)**2-2)**2-R(8*c**2*(1+c),0)
pos('43, case C+, c<=.93',16*m2*(4*c**2-1)**2-A**2,'866/1000','93/100')
pos('pattern 4',c**3+sp.Rational(1896,1000)*c**2-sp.Rational(28285,10000)*c+1,'1/2','7321/10000')
good=all(ok) and len(ok)==15;print('ALL OK' if good else 'FAIL');sys.exit(not good)
