from sympy import *
r,m,n,A=symbols('r m n A',real=True)
G=(r**2+4*r-2)/3-m
W={
'L1':n**2/4+3*m*n/4+4*n+2*m+Rational(21,2),
'L3':(r+3)**2/4+2*m+9*n/8+10,
'L4':n**2/4+n*m/2+25*n/8+2*m+r+11,
'L5':9*n**2/32+n*m/2+27*n/8+2*m+r+Rational(27,2),
'L7':(n/2-1)*(2*m+5)+r+m+8,
'L9':(n/2-1)*(m+2+n/2)+r+7,
'L8':(n/2-1)*(r+2*m+8)/2+r+m/2+7,
}
U={
'L1':(m+3)*((n+A)/2+2)+A*(n-A)+n+A+n/4+Rational(9,2),
'L5':(n/2+2)*(m+A+3)+A*(n-2*A)+9*n/8+r+7,
'L4':(n/2+2)*(m+3)+A*(n-A+1)+n+r+n/8+7,
}
claims={'L1':5*r**2/96-29*r/12-Rational(35,3),'L4':r**2/12-67*r/24-Rational(35,3),'L5':5*r**2/96-73*r/24-Rational(85,6),
'L8':5*r**2/96-37*r/24-Rational(187,24),'L9':r**2/12-2*r/3-Rational(23,3)}
for k in claims:
    d=expand((G-W[k]).subs(n,r-m))
    # minimize over m (if quadratic in m with positive coeff) or m>=0
    a=Poly(d,m).all_coeffs()
    if len(a)==3 and a[0]>0:
        mm=solve(diff(d,m),m)[0]; dmin=simplify(d.subs(m,mm))
    else: dmin=d
    print(k,'G-W =',d,' | min-form',simplify(dmin),' claim',claims[k],' diff(min-claim)=',simplify(expand(dmin-claims[k])))
# U at max A equals W
print('L1 U(n/2)-W',simplify(U['L1'].subs(A,n/2)-W['L1']))
print('L5 U(3n/8+1/2)-W',simplify(U['L5'].subs(A,3*n/8+Rational(1,2))-W['L5']), ' dU/dA root', solve(diff(U['L5'],A),A))
print('L4 U(n/2-1)-W',simplify(U['L4'].subs(A,n/2-1)-W['L4']))
for k,c in [('L1',(5,-232,-1120)),('L5',(5,-292,-1360)),('L8',(5,-148,-748)),('L4',(2,-67,-280))]:
    print(k,'root',[N(x) for x in solve(c[0]*r**2+c[1]*r+c[2],r)])
