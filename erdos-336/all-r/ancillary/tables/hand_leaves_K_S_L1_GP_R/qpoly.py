import sympy as sp
R,s=sp.symbols('R s')
lhs=192*(R-s)*(R-1-2*s)+12*(s+1)*(R+5)**2-192*(s+1)
rhs=16*(s+1)*(2*R-3*s)**2-144*(s+1)
Q=sp.expand(rhs-lhs)
Qn=(52*s-140)*R**2+(-192*s**2+264*s-120)*R+144*s**3-240*s**2-252*s-252
print("Q from inequality:",sp.collect(Q,R)); print("matches note:",sp.expand(Q-Qn)==0)
print("Q(3s+3)=",sp.factor(sp.expand(Q.subs(R,3*s+3))), " expanded:",sp.expand(Q.subs(R,3*s+3)))
print("Q'(3s+3)=",sp.expand(sp.diff(Q,R).subs(R,3*s+3)))
mx=0
for sv in range(3,14):
    roots=[complex(x) for x in sp.Poly(Q.subs(s,sv),R).nroots()]
    rr=max(x.real for x in roots if abs(x.imag)<1e-9) if any(abs(x.imag)<1e-9 for x in roots) else None
    print(sv, "largest real root", rr); mx=max(mx, rr or 0)
# numeric: Q>=0 for all s in [3,2000], R in [max(66,3s+3), 3000]
bad=[(sv,Rv) for sv in range(3,400) for Rv in range(max(66,3*sv+3),1500) if Qn.subs({s:sv,R:Rv})<0][:5]
print("numeric Q<0 cases (s<400,R<1500):",bad)
