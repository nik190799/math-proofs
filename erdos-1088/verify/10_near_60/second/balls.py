# Second program for the inequalities of Lemma 21, in ball arithmetic (python-flint). usage: balls.py [t0|w|N]  (with an argument: a deliberately wrong constant is used, and the program must report a failure)
import sys
from flint import arb,ctx,fmpq
ctx.prec=120; PL=sys.argv[1] if len(sys.argv)>1 else ''
fails=0
def cov(name,f,a,b,depth=16):
    global fails
    st=[(a,b,0)]; n=0
    while st:
        x,y,d=st.pop(); v=f(arb((x+y)/2,((y-x)/2)*arb('1.0000001'))); n+=1
        if v>0: continue
        if d>=depth or v<0: print('FAIL',name,'near',x.str(8)); fails+=1; return
        m=((x+y)/2).mid(); st+=[(x,m,d+1),(m,y,d+1)]
    print('ok  ',name,n)
t0=arb('1.0138') if PL!='t0' else arb('1.0'); t0=t0.lower(); t1=(arb.pi()/3).upper()
c=lambda t:2*(t/2).sin(); e=lambda t:1-c(t); C=lambda t:t.cos(); S=lambda t:t.sin()
T=lambda n,f:cov(n,f,t0,t1)
T('step1 |c2-1|,|c3-1|>.05',lambda t:(2*S(t)-arb('1.05')).min(2*S(3*t/2)-arb('1.05')))
T('e<.03',lambda t:arb('.03')-e(t))
T('lines p_ip_j',lambda t:C(t)-arb('.05'))
T('c3-c>1 factor 4s^2+2s-1',lambda t:c(t)**2+c(t)-1)
T('cubic',lambda t:c(t)**6-6*c(t)**4+9*c(t)**2-1)
T('z1 between',lambda t:2*C(t)-e(t)); T('cos2t<0',lambda t:-C(2*t))
# step 4, z1 : functions of f=q e, exact expressions (no series): F,D,g,h
T('slope',lambda t:c(t)*S(t-arb('.04'))-arb('.79')); T('g root',lambda t:arb('.79')*arb('.04')-(C(t)-arb('.5')))
T('h left root',lambda t:arb('.08')*c(t)*S(t)-(2*C(t)-1)-arb('.008'))
def E(t): x=e(t); return arb((x.upper().max(arb(0)))/2,x.upper()/2)      # [0,e]
def h(t,q): E0=E(t); x=q*E0; r=1-arb(1)*x*x/12*arb(.5,.5); s4=c(t)*q*q*r  # 4c sin^2(x/2)/e^2 = c q^2 r, r in [1-x^2/12,1]
def h(t,q):
    E0=E(t); x=q*E0; u=arb(.5,.5); r=1-x*x/12*u; r1=1-x*x/6*u
    return 1+c(t)*q*q*r-2*((1+c(t)*q*q*E0*r/2)*C(t)+c(t)*q*r1*S(t))
hi=arb('3') if PL!='w' else arb('1.6')
T('h(1.2e)<0',lambda t:-h(t,arb('1.2'))); T('h(%s e)>0'%hi.str(3),lambda t:h(t,hi))
T('D(w-u)>F(u)',lambda t:c(t)**2*arb('1.44')*(1-(arb('3.04')*E(t))**2/12)-1-arb('.0016'))
T('quartic term of F(w): c w^4/12 <= .007 e^2',lambda t:arb('.007')-c(t)*81*E(t)**2/12)
T('D(w-u)<F(w)',lambda t:1-arb('.2416')-9*e(t)-arb('.007'))
T('z2: |a-z2|>e',lambda t:1-c(t)*S(2*t)**2); T('z2: D(v)>e^2',lambda t:arb('.5')-C(2*t)-S(2*t))
T('c+1<4c cos^2(g/2)',lambda t:4*c(t)*(1-arb('.0007'))-c(t)-1)
d1=(arb.pi()/3-t0).upper()
cov('e>=.86d',lambda d:arb(3).sqrt()/2*(1-d*d/24)-arb('.86'),arb(0),d1)
cov('b=0: sqrt(2ce)cos3d>c sin3d',lambda d:(arb('1.72')*arb('.97')).sqrt()*C(3*d)-3*d.upper().sqrt(),arb(0),d1)
# step 5, case b>0: chain of constants, coefficient of e Q^2 is 1/(2c)
def P(n,v):
    global fails
    ok=v>0; fails+=not ok; print('ok  ' if ok else 'FAIL',n)
X=arb('2.24'); P('x<=2.24',X*X-X*(2+arb('.03')/(2*arb('.97')))-arb('.5')); em=X*arb('.05')**2; w=em*(1+X); R=(1-w).sqrt(); P('R>=.99',R-arb('.99'))
gm=arb('.0513')/arb('1.98'); P('b/g>=.98',arb('.99')*(1-gm**2*4/24)-arb('.98')); em=X*gm**2; P('e<.0016',arb('.0016')-em); em=arb('.0016')
P('e^2/Q^2>=1.98e',2-(1+X)**2*em-gm**2/(2*arb('.998'))-arb('1.98')); q0,q1=1/X.sqrt(),1/arb('1.98').sqrt()
R=(1-em*(1+X)).sqrt(); k=(1+R)*(1-gm**2/8); P('1.997',k-arb('1.997'))
for q in (q0,q1): P('1.09',arb('1.09')-(q+1/q)/k)
Y=arb('1.1') if PL!='N' else arb('1.35'); d=em/arb('.86')
P('lemma N (%s)'%Y.str(3),C(3*d)-Y/arb(2).sqrt()-3*d/(2*em).sqrt()-3*d*Y*em.sqrt())
print('failures',fails)
