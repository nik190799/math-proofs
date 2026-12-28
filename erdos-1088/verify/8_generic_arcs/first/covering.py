# Exact rational proof that the charts of charts.json cover L in [1/4, pi), t in the open range, t not a rigid ratio.  usage: covering.py charts.json [charts taken away: a test]
# pi is replaced by the unfavourable one of PL < pi < PH. Hand facts used (each is a one-line inequality):
#  (Y) chart EP=2,0,2,1, U<=A, T<=qq : covers {x = LS*U^2, 0 <= d <= qq*|x|}, |x|<=A^2.   (X) chart EP=1,2,0,2: u = x/d = LS*U, d = T^2.
#  (Fold) LA=2: u = LC0/(1-d) + LS*U^2 ; LA=3: u = (LC0/2)/(1-d/2) + LS*U^2 (both LS present): for d in [0,d0], u covers [c/(1-k d0) - A^2, c + A^2] (c = LC0 or LC0/2).
#  corner L* = 2pi/3, pi: points with d <= qq|x| lie in (Y); points with d > qq|x| have |u| < 1/qq, so (X)+(Fold) must cover u in [-1/qq,1/qq] x d in [0,B^2].
#  spots: charts x=+-U,d=UT (U<=.001,|T|<=1) and x=UT,d=+-U cover the square |x|,|d|<=.001 (|d|<=|x| or |x|<=|d|); ledger.py checks that every box of a middle chart that is not closed lies in a square.
#  The strips along the curves, the points where they meet the rigid ratios, and the parts of the charts 17, 21, 22, 23 without a run are treated in strips.py, strips_new.py, left_out.py and ledger.py.
import sys,json
from fractions import Fraction as F
J=json.load(open(sys.argv[1]))
# The charts 85, 96, 99, 109 and 113 to 118 are not used; these and the charts taken away are replaced by dummies (family 99) so that no check can use them.
UNUSED={85,96,99,109,113,114,115,116,117,118}|set(int(x) for x in sys.argv[2:])
for k in UNUSED: J[k]=['unused',99,0,1,[0,0],[0,0],[1,1],{'CH':0}]
q=lambda x: F(1,3) if x=='1/3' else F(1,5) if x=='1/5' else F(2,5) if x=='2/5' else F(str(x))
PL,PH=F(314159265358979,10**14),F(314159265358980,10**14); LMIN=F(1,4)
TOP={0:F(1),1:F(1,2),2:F(1,2)}; RIG={0:[F(1,3)],1:[F(1,4)],2:[F(1,4),F(1,3)]}
def gridcover(R,x0,x1,y0,y1):
    xs=sorted({x0,x1}|{v for r in R for v in r[:2] if x0<v<x1}); ys=sorted({y0,y1}|{v for r in R for v in r[2:] if y0<v<y1})
    return [(a,b,c,d) for a,b in zip(xs,xs[1:]) for c,d in zip(ys,ys[1:]) if not any(r[0]<=a and b<=r[1] and r[2]<=c and d<=r[3] for r in R)]
def rects(J,f,log):
    A=[j for j in J if j[1]==f]; R=[]
    for j in A:
        if j[7]['CH']==7:
            t=[q(j[2])+j[3]*q(v) for v in j[5]]; L1=q(j[4][1]); R.append((q(j[4][0]),PH if L1>PH else L1,min(t),max(t)))
    for t0 in [F(0),TOP[f]]+RIG[f]:
        for sg in (1,-1):
            if (t0==0 and sg<0) or (t0==TOP[f] and sg>0): continue
            for P in (0,1):
                lo,hi=(PL,PH) if P else (2*PL/3,2*PH/3)
                C=[j for j in A if j[7]['CH']==9 and q(j[2])==t0 and ('PI' in j[7])==bool(P) and 'LCV' not in j[7]]
                Y=[j for j in C if j[7]['EP']=='2,0,2,1' and j[3]==sg and j[4][0]==0 and j[5][0]==0]
                X=[j for j in C if j[7]['EP']=='1,2,0,2' and j[3]==sg]
                Fo=[j for j in C if j[7].get('LA') in (2,3) and j[3]==sg and j[4][0]==0 and j[5][0]==0]
                for side in ((-1,) if P else (1,-1)):
                    ys=[j for j in Y if j[7]['LS']==side]
                    if not ys: continue
                    A2=min(q(j[4][1])**2 for j in ys); qq=min(q(j[5][1]) for j in ys)
                    for B in (F(32,100),F(15,100)):
                        B2=B*B; D=[]   # rectangles in (d, side*u)
                        for j in X:
                            us=sorted(side*j[7]['LS']*q(v) for v in j[4]); D.append((q(j[5][0])**2,q(j[5][1])**2,*us))
                        for la in (2,3):
                            fs={j[7]['LS']:j for j in Fo if j[7]['LA']==la}
                            if 1 in fs and -1 in fs and side==1:
                                a2=min(q(fs[s][4][1])**2 for s in fs); d0=min(q(fs[s][5][1])**2 for s in fs); k=F(1) if la==2 else F(1,2); clo,chi=(2*PL/3,2*PH/3) if la==2 else (PL/3,PH/3)
                                for dd in [d0*m/64 for m in range(1,65)]:          # piecewise: on [dd-d0/64, dd] u covers [chi/(1-k dd)-a2, clo/(1-k(dd-d0/64))+a2]
                                    D.append((dd-d0/64,dd,chi/(1-k*dd)-a2,clo/(1-k*(dd-d0/64))+a2))
                        if not gridcover(D,F(0),B2,F(0),1/qq):
                            box=(hi-A2,hi) if side<0 else (lo,lo+A2); R.append((*box,*sorted((t0,t0+sg*B2)))); log.append('f%d t0=%s sg=%d %s side %d: corner |x|<=%s, d<=%s'%(f,t0,sg,'pi' if P else '2pi/3',side,A2,B2)); break
    return R
log=[]; ok=True
print('charts',len(J))
for f in range(3):
    R=rects(J,f,log); u=gridcover(R,LMIN,PH,F(0),TOP[f])
    print('family',f,'rectangles',len(R),'uncovered cells',len(u),[tuple(map(float,c)) for c in u[:4]]); ok&=not u
for l in log: print('  ',l)
red=[k for k in range(len(J)) if J[k][1]!=99 and J[k][7].get('LCV') is None and not gridcover(rects(J[:k]+J[k+1:],J[k][1],[]),LMIN,PH,F(0),TOP[J[k][1]])]
print('omitting one chart -> gap found for %d of %d (spot charts excluded); not needed:'%(sum(1 for j in J if 'LCV' not in j[7])-len(red),sum(1 for j in J if 'LCV' not in j[7])),[(k,J[k][0],J[k][1]) for k in red])
# every spot square used by driver.py (list SP there) must be covered by its charts: x=+-U,d=UT (|T|<=1) and x=UT,d=+-U; at (pi/3,1): x=dU (|U|<=4.09), x=+-U,d=UT (T<=.3)
def sq(f,te,lcv):
    c={(j[7]['EP'],j[7]['LS'],j[3]) for j in J if j[1]==f and j[2]==te and j[7].get('LCV')==lcv and 'LA' not in j[7] and j[4]==[0,.001] and j[5]==[-1,1]}
    return ('1,0,1,1',1,1) in c and ('1,0,1,1',-1,1) in c and ('1,1,1,0',1,1) in c and ('1,1,1,0',1,-1) in c
for a in [(0,'1/5',300),(2,'1/3',180),(0,'1/3',180),(2,'2/5',300)]: s_=sq(*a); ok&=s_; print('spot square',a,'covered' if s_ else 'NOT COVERED')
for a in [(0,1,-1),(2,0,1)]:
    c=[(j[7]['EP'],j[7]['LS'],j[4],j[5]) for j in J if j[7].get('LCV')==120 and (j[1],j[2],j[3])==a]
    # at (pi/3,1) in (sym) chart 85 (x = dU, d = T, T <= .001) is not used; chart 112 (x = dU, d = T^2, |U| <= 4.1, T <= .32 > sqrt(.001)) covers |x| <= 4.1 d for d <= .001 in its place
    if a==(0,1,-1): c=[(('1,1,0,1',1,[-4.1,4.1],[0,.001]) if (x[0],x[1],x[2])==('1,2,0,2',1,[-4.1,4.1]) and F(str(x[3][0]))==0 and F(str(x[3][1]))**2>=F(1,1000) else x) for x in c]
    s_=all(x in c for x in [('1,1,0,1',1,[-4.1,4.1],[0,.001]),('1,0,1,1',1,[0,.001],[0,.3]),('1,0,1,1',-1,[0,.001],[0,.3])]); ok&=s_; print('spot square L=pi/3',a,'covered' if s_ else 'NOT COVERED')
print('COVERED' if ok else 'NOT COVERED'); sys.exit(0 if ok else 1)
