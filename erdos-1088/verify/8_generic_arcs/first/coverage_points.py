# coverage_points.py N: a test of the covering in (sym) with N points, written without use of covering.py, strips.py, strips_new.py, left_out.py, ledger.py. Each point (L,t), chosen at random scales about
# the corners and the curves, is pulled back into every chart used (the regions with a run, without the strips that the certificate leaves out). Then it is counted how many points
# lie in one chart only, so that taking this chart away would be noticed. 40 digits. The last line is RESULT ok if every point is covered. (A test, not a proof.)
from mpmath import mp,mpf,pi,sqrt
import random,json,sys,os,collections
mp.dps=40; rnd=random.Random(3); J=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'charts.json'))); UN={85,96,99,109,113,114,115,116,117,118}
used=[k for k in range(len(J)) if J[k][1]==0 and k not in UN]; m=lambda v:(mpf(int(v[0]))/int(v[2]) if isinstance(v,str) else mpf(str(v)))
# the regions for which there is a run (plan.json)
PART={17:[(0,.06,0,.3),(.06,.25,.03,.3)],23:[(0,.06,0,.3),(.06,.25,.03,.3)],21:[(0,.061,0,.09),(.06,.25,.05,.32)],22:[(0,.061,0,.09),(.06,.0905,.018,.0905)]}
RECT={k:[tuple(m(x) for x in r) for r in PART.get(k,[tuple(J[k][4]+J[k][5])])] for k in used}
RECT={k:[(a,min(b,pi) if J[k][7]['CH']==7 else b,c,d) for a,b,c,d in v] for k,v in RECT.items()}
def pre(k,L,t):
    _,_,te,sg,_,_,_,e=J[k]; te=m(te)
    if e['CH']==7: return L,(t-te)/sg
    LC=pi if 'PI' in e else pi*e['LCV']/360 if 'LCV' in e else 2*pi/3; LS=e.get('LS',1); LA=e.get('LA',0); SX=e.get('SX',1); E=tuple(int(c) for c in e['EP'].split(','))
    x=L-LC; d=(t-te)/sg
    if LA in(4,5,7):    # coordinates (x,a)
        a=(L*(1-t) if LA!=7 else L*(1+t))/2-pi/3; X=-x if LA==4 else SX*x; Y=LS*a
        if X<0 or Y<0: return None
        if E==(1,0,2,1): return (X,Y/X**2) if X else None
        if E==(2,0,2,1): return (sqrt(X),Y/X) if X else None
        if E==(1,1,2,1): return (Y/X,X*X/Y) if X and Y else None
    if LA==8:           # x' = pi-L=(pi/4)d+LS U^a T^b
        v=LS*(-x-pi/4*d)
        if E==(1,2,0,1): return (v/d**2,d) if d>0 else None
        if E==(2,1,1,1): return (v/d,d*d/v) if d>0 and v>0 else None
    if LA in(2,3,6):
        if d<=0: return None
        c=LC/(1-d) if LA==2 else LC/2/(1-d/2) if LA==3 else -LC/(1+d)
        u=LS*(x/d-c); return (sqrt(u),sqrt(d)) if u>=0 else None
    X=LS*x
    if E==(1,2,0,2): return (X/d,sqrt(d)) if d>0 else None
    if E==(2,0,2,1): return (sqrt(X),d/X) if X>0 else None
    if E==(1,0,1,1): return (X,d/X) if X>0 else None
    if E==(1,1,1,0): return (d,X/d) if d>0 else None
    raise Exception((k,E,LA))
W=mpf('.0624')
def left(k,L,t):       # is the point left out by the certificate?
    e=J[k][7]; x1,x2=L-5*pi/6,L-pi/2; a1=L*(1-t)/2-pi/3; a2=L*(1+t)/2-pi/3; c1=2*pi/3/(1-t); c2=2*pi/3/(1+t)
    if e['CH']==7:
        if 0<t<=.332 and (abs(L-c1)<=W*t or abs(L-c2)<=W*t): return True
        if t>=.335 and abs(L-c2)<=W*(1-t): return True
        if J[k][2]==0 and t<=mpf('.1023') and abs(L-2*pi/3)<=mpf('4.09')*t: return True
    if k in(11,) and (abs(L-c1)<=W*t or abs(L-c2)<=W*t): return True
    if k==112 and abs(L-c2)<=W*(1-t): return True
    if k==14 and (1-t<=mpf('.1023') and abs(L-pi/3)<=mpf('4.09')*(1-t) or abs(L-pi/3)<=.001 and 1-t<=.001): return True
    if k==6 and abs(a1)<=mpf('.0198')*(pi-L): return True
    if k==16 and 1-t<=mpf('.0099')**2 and abs((pi-L)/(1-t)-pi/4)<=mpf('.00099'): return True
    if e['CH']==7 or k in(121,122,103,104):
        for x,a,X,d in((x1,a1,mpf('.0099'),t-mpf(1)/5),(x2,a2,mpf('.0063'),t-mpf(1)/3)):
            if abs(x)<=.00099 and abs(d)<=.00099 or abs(x)<=X and abs(a)<=.29*abs(x): return True
    if k in(77,79) and abs(a1)<=.29*abs(x1): return True
    if k in(88,90) and abs(a2)<=.29*abs(x2): return True
    return False
def covers(L,t):
    r=[]
    for k in used:
        p=pre(k,L,t)
        if p and any(a<=p[0]<=b and c<=p[1]<=d for a,b,c,d in RECT[k]) and not left(k,L,t): r.append(k)
    return r
lg=lambda a,b:mpf(10)**rnd.uniform(a,b); sgn=lambda:rnd.choice((1,-1)); third=mpf(1)/3
def sample():
    c=rnd.randrange(12)
    if c==0: return mpf(rnd.uniform(.25,3.14159)),mpf(rnd.uniform(0,1))
    if c==1: L0,t0=rnd.choice(((5*pi/6,mpf(1)/5),(pi/2,third),(pi,third),(2*pi/3,mpf(0)),(pi/3,mpf(1)),(2*pi/3,mpf(1)),(pi,mpf(1)),(pi,mpf(0)))); return L0+sgn()*lg(-8,-.7),t0+sgn()*lg(-8,-.7)
    if c in(2,3): L0,t0=rnd.choice(((5*pi/6,mpf(1)/5),(pi/2,third),(pi,third),(2*pi/3,mpf(0)),(pi/3,mpf(1)),(2*pi/3,mpf(1)),(pi,mpf(1)),(pi,mpf(0)))); x=lg(-8,-.7); return L0+sgn()*x,t0+sgn()*x*lg(-1.2,1.2)
    if c in(4,5): t=rnd.choice((lg(-8,-.477),mpf(rnd.uniform(0,.333)))); return 2*pi/3/(1-t)+sgn()*lg(-9,-1)*t,t      # C1
    if c in(6,7): t=rnd.choice((lg(-8,-.01),1-lg(-8,-.01),mpf(rnd.random()))); return 2*pi/3/(1+t)+sgn()*lg(-9,-1)*min(t,1-t),t   # C2
    if c==8: t=1-lg(-8,-.31); return 4*pi/3/(1+t)+sgn()*lg(-6,-.5)*(1-t),t     # C3
    if c==9: x=lg(-8,-.6); a=sgn()*x*lg(-6,.3)*x**rnd.choice((0,1)); L,s=rnd.choice(((5*pi/6+sgn()*x,1),(pi/2+sgn()*x,-1),(pi-x,1))); return L,(1-2*(a+pi/3)/L)*s   # at the three points of C1, C2 in (x,a)
    if c==10: d=lg(-9,-.5); return pi-d*(pi/4+sgn()*lg(-9,-1)*d**rnd.choice((0,1))),1-d
    if c==11: d=lg(-6,-.5); return rnd.choice((2*pi/3,pi/3))+d*rnd.uniform(-4.5,4.5),1-d
N=int(sys.argv[1]); un=[]; need=collections.Counter(); wit={}; tot=0
while tot<N:
    L,t=sample()
    if not(.25<L<pi and 0<t<1) or t==third: continue
    tot+=1; r=covers(L,t)
    if not r: un.append((mp.nstr(L,12),mp.nstr(t,12)))
    elif len(r)==1: need[r[0]]+=1; wit.setdefault(r[0],(mp.nstr(L,10),mp.nstr(t,10)))
print('points',tot,'uncovered',len(un),un[:6])
print('removal noticed (chart: points lost):',{k:need[k] for k in used if need[k]})
print('removal NOT noticed:',[k for k in used if not need[k]])
print('witnesses',{k:wit[k] for k in sorted(wit) if k>=97})
print('RESULT','ok' if not un else 'POINTS NOT COVERED'); sys.exit(1 if un else 0)
