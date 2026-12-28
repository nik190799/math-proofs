# strips_new.py [PLANT 1..8]: the boxes that the functions strip_curves and strip_spots of certificate.cpp leave out lie in the images of the charts 11, 77 to 80, 88 to 91, 103 to 108, 110, 111, 119 to 137 (sym only),
# and the parts of the charts 17, 21, 22, 23 for which there is no run lie in the charts 138 to 141 and 18 to 20. (1) identities of the chart maps (sympy), (2) inequalities in rational numbers, pi in [PL,PH].
# PLANT makes one chart smaller; the program must then print FAIL.
import sys,json,os,sympy as sp
from fractions import Fraction as F
J=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'charts.json'))); P=int(sys.argv[1]) if len(sys.argv)>1 else 0
if P==1: J[119][5]=[.33,.5765]
if P==2: J[126][4]=[0,.09]
if P==3: J[131][5]=[0,.25]
if P==4: J[133][5]=[0,3.0]
if P==5: J[137][5]=[0,.2]
if P==6: J[124][5]=[.28,.80]
if P==7: J[141][4]=[1.0507,1.09]
if P==8: J[140][4]=[.99,1.04]
U,T,x,a,pi,w=sp.symbols('U T x a pi w',positive=True); q=lambda v:sp.Rational(str(v)) if isinstance(v,(int,float)) else sp.Rational(v)
def fwd(k,u,v):
    n,f,te,sg,L,Tr,_,e=J[k]; assert f==0; te=q(te)
    if e['CH']==7: return u,te+sg*v
    LC=pi*sp.Rational(2,3); LC=pi if 'PI' in e else pi*sp.Rational(e['LCV'],360) if 'LCV' in e else LC
    E=[int(c) for c in e['EP'].split(',')]; m=u**E[0]*v**E[1]; d=u**E[2]*v**E[3]; LS=e.get('LS',1); SX=e.get('SX',1); LA=e.get('LA',0)
    if LA==0: return LC+LS*m,te+sg*d
    if LA==2: return LC+LS*m+LC*d/(1-d),te+sg*d
    if LA==3: return LC+LS*m+LC*d/2/(1-d/2),te+sg*d
    if LA==6: return LC+LS*m-LC*d/(1+d),te+sg*d
    if LA==4: L_=LC-m; return L_,te+sg*(-2*(m/3+LS*d)/L_)
    if LA==5: L_=LC+SX*m; return L_,te+sg*2*(sp.Rational(2,5)*SX*m-LS*d)/L_
    if LA==7: L_=LC+SX*m; return L_,te+sg*(2*LS*d-sp.Rational(4,3)*SX*m)/L_
    if LA==8: return LC-LC/4*d-LS*m,te+sg*d
z=lambda e:sp.simplify(e)==0; ok=True
def chk(n,v):
    global ok; ok&=bool(v); print(n,'ok' if v else 'FAILED')
R=lambda k:([F(str(v)) for v in J[k][4]],[F(str(v)) for v in J[k][5]])
C1=lambda L,t:L*(1-t)/2-pi/3; C2=lambda L,t:L*(1+t)/2-pi/3
# curves: (L-c(t)) = +-U^2 t (or (1-t)); t=T^2 or 1-T^2
for ks,c,near0 in (((103,121),lambda t:2*pi/3/(1-t),1),((104,122),lambda t:2*pi/3/(1-t),1),((105,119),lambda t:2*pi/3/(1+t),1),((106,120),lambda t:2*pi/3/(1+t),1),((107,123),lambda t:2*pi/3/(1+t),0),((108,124),lambda t:2*pi/3/(1+t),0)):
    s=J[ks[0]][7]['LS']
    for k in ks:
        L,t=fwd(k,U,T); chk('%d identity'%k,z(t-(T**2 if near0 else 1-T**2)) and z(L-c(t)-s*U**2*T**2) and J[k][7]['LS']==s and R(k)[0][0]==0 and R(k)[0][1]**2>=F(624,10**4))
    (p,q1),(q2,r)=R(ks[0])[1],R(ks[1])[1]; chk('%s range of t'%(ks,),p==0 and q2<=q1 and r**2>=(F(332,1000) if near0 else F(665,1000)))
# cones at the spots: x=L-L0=+-U^2, a=+-U^2 T
for ks,L0,C,X in ((range(125,129),5*pi/6,C1,F(99,10**4)),(range(129,133),pi/2,C2,F(63,10**4))):
    sg=set()
    for k in ks:
        L,t=fwd(k,U,T); sx,sa=J[k][7]['SX'],J[k][7]['LS']; sg.add((sx,sa)); chk('%d identity'%k,z(L-L0-sx*U**2) and z(C(L,t)-sa*U**2*T)); (u0,u1),(t0,t1)=R(k); chk('%d range'%k,u0==0 and t0==0 and u1**2>=X and t1>=F(29,100))
    chk('all four signs',len(sg)==4)
# a determines t for given L (C1, C2 linear in t), so (x,a) are coordinates.  strip 6 at (pi,1/3): |a|<=.0198x, x<=1/16; 133,134: x=U, a=+-U^2T; 110,111: x=UT, a=+-U^2T
for k in (133,134,110,111):
    L,t=fwd(k,U,T); s=J[k][7]['LS']; chk('%d identity'%k,z(pi-L-(U if k>120 else U*T)) and z(C1(L,t)-s*U**2*T))
B=min(R(k)[1][1] for k in (133,134)); chk('strip 6',min(R(k)[0][1] for k in (133,134))>=F(1,16) and all(R(k)[0][1]>=F(198,10**4) and R(k)[1][1]>=1/B for k in (110,111)) and {J[133][7]['LS'],J[134][7]['LS']}=={1,-1}=={J[110][7]['LS'],J[111][7]['LS']})
# corner (2pi/3,0): |x|<=4.09t, t<=.1023: chart 11 (x=UT^2,t=T^2)
L,t=fwd(11,U,T); chk('corner',z(L-2*pi/3-U*T**2) and z(t-T**2) and R(11)[0][0]<=-F(409,100) and R(11)[0][1]>=F(409,100) and R(11)[1][1]**2>=F(1023,10**4) and R(11)[1][0]==0)
# chart 16 near (pi/4,0): v=u-pi/4, |v|<=.00099, d=T^2, T<=.0099.  135: v=U d; 136,137: v=+-U, d=UT
L,t=fwd(135,U,T); chk('135',z(L-(pi-(pi/4+U*T)*T)) and z(1-t-T) and R(135)[1][1]>=F(99,10**4)**2)
for k in (136,137): L,t=fwd(k,U,T); chk('%d'%k,z(L-(pi-(pi/4+J[k][7]['LS']*U)*U*T)) and z(1-t-U*T) and R(k)[0][1]>=F(99,10**5) and R(k)[1][1]>=1/min(-R(135)[0][0],R(135)[0][1]))
L,t=fwd(16,U,T); chk('16',z(pi-L-U*T**2) and z(1-t-T**2))
# cone formula used in the spot charts x=LS U, d=T U: a/x
X_=sp.symbols('X_',real=True); Q=sp.symbols('Q',real=True)
chk('spot cones',z(C1(5*pi/6+X_,sp.Rational(1,5)+Q*X_)/X_-(sp.Rational(2,5)-5*pi/12*Q-Q*X_/2)) and z(C2(pi/2+X_,sp.Rational(1,3)+Q*X_)/X_-(sp.Rational(2,3)+pi/4*Q+Q*X_/2)))
# ---- parts of the charts 17, 21, 22, 23; t0 = 1, d = 1-t
PL,PH=F(314159265358979,10**14),F(314159265358980,10**14)
# 17: L = pi - U^2, d = U^2 T (EP 2,0,2,1, LS -1, PI); part U in [.06,.25], T <= .031 -> 138: L = U, d = T (CH 7, te 1, sg -1)
e=J[17][7]; chk('17 form',e['EP']=='2,0,2,1' and e['LS']==-1 and 'PI' in e and J[17][2]==1 and J[17][3]==-1)
(a,b),(c,dd)=R(138); u1=R(17)[0][1]
chk('17 -> 138', PH-u1**2>=a and PL-F(6,100)**2<=b and u1**2*F(31,1000)<=dd and c==0 and J[138][7]['CH']==7)
# 23: L = 2pi/3 + U^2, d = U^2 T -> 139
e=J[23][7]; chk('23 form',e['EP']=='2,0,2,1' and e['LS']==1 and 'PI' not in e and 'LCV' not in e)
(a,b),(c,dd)=R(139); u1=R(23)[0][1]
chk('23 -> 139', 2*PL/3+F(6,100)**2>=a and 2*PH/3+u1**2<=b and u1**2*F(31,1000)<=dd and c==0)
# 21, 22 (LA 3): x/d = c(d) +- U^2, c(d) = (pi/3)/(1-d/2), d = T^2; 140, 141 (x = dU, d = T^2): x/d = U; 18: x/d <= 1, 19: x/d >= 1.1; 20 covers T >= .0899.
for k in (21,22,140,141,18,19,20): e=J[k][7]; assert J[k][1:4]==[0,1,-1]
chk('140/141/18/19 form',all(J[k][7]['EP']=='1,2,0,2' and J[k][7].get('LA',0)==0 for k in (140,141,18,19,20)) and J[21][7]['LA']==3==J[22][7]['LA'] and J[21][7]['LS']==1 and J[22][7]['LS']==-1)
c=lambda d,lo:(PL if lo else PH)/3/(1-d/2)
Tm=F(9,100); chk('T ranges', R(140)[1][1]>=Tm and R(141)[1][1]>=Tm and R(20)[1][0]<=F(899,10**4) and R(20)[0][0]<=1 and R(20)[0][1]>=F(11,10))
chk('18/19', R(18)[0][1]>=1 and R(19)[0][0]<=F(11,10))
# [1, 1.1] at each T in [0,.09] is covered by 140 [.99,1.0437], 22 [c-u22^2, c], 21 [c, c+.061^2], 141 [1.0507,1.105];
# u22 = .061 for T < .018, .0905 for T in [.018,.0905] (the runs in plan.json); c increases with T.
a40,b40=R(140)[0]; a41,b41=R(141)[0]
chk('140 low',a40<=1); chk('141 high',b41>=F(11,10))
chk('21 meets 141', c(0,True)+F(61,1000)**2>=a41)
chk('22 meets 140, T<.018', c(F(18,1000)**2,False)-F(61,1000)**2<=b40)
chk('22 meets 140, T in [.018,.09]', c(Tm**2,False)-F(905,10**4)**2<=b40)
PLAN=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'plan.json')))
chk('regions of 21 and 22 in plan.json', PLAN['21'][0][0]==[0,.061,0,.09] and [p[0] for p in PLAN['22']]==[[0,.061,0,.09],[.06,.0905,.018,.0905]])
print('RESULT','COVERED' if ok else 'FAIL','plant',P); sys.exit(0 if ok else 1)
