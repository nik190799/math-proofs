# Checks the formulas for g in the proof of Lemma 31: every line must be 0.
from sympy import *
t,u=symbols('t u',real=True);s=1/sqrt(3)
Pb=Matrix([1-s*cos(t),-s*sin(t)]);Qa=Matrix([s*cos(u),s*sin(u)]);Qb=Matrix([1-s*cos(u),-s*sin(u)])
g=lambda p,q:p.dot(q)-q.dot(q)/2
Z=lambda e:print(simplify(expand(expand_trig(e))))
Z(g(Pb,Qa)-(s*cos(u)-cos(t-u)/3-Rational(1,6)))
Z(g(Pb,Qb)-(Rational(1,3)-s*cos(t)+cos(t-u)/3))
for e in(1,-1):
  T=Matrix([Rational(1,2),e*s/2]); Z(2*g(Pb,T)-(Rational(2,3)-Rational(2,3)*cos(t-e*pi/6)))
