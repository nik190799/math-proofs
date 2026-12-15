import sympy as sp
R,s=sp.symbols('R s')
Qn=(52*s-140)*R**2+(-192*s**2+264*s-120)*R+144*s**3-240*s**2-252*s-252
print("note Q(3s+3)=",sp.expand(Qn.subs(R,3*s+3)), " Q'(3s+3)=",sp.expand(sp.diff(Qn,R).subs(R,3*s+3)))
for sv in [3,4,5,13,14]:
    print(sv,[round(complex(x).real,3) for x in sp.Poly(Qn.subs(s,sv),R).nroots() if abs(complex(x).imag)<1e-9])
f=sp.lambdify((s,R),Qn)
print("note Q<0 for s>=3, R>=max(66,3s+3) up to s<2000,R<6000:",[(a,b) for a in range(3,2000) for b in range(max(66,3*a+3),6000,7) if f(a,b)<0][:3])
