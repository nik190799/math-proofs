# ledger.py WORKDIR [charts taken away]: reads the lists WORKDIR/boxes/K.txt written by driver.py and checks in rational arithmetic, for every chart used, that its rectangle is filled by
#  - the runs listed there (regions), without the boxes that were not closed;
#  - boxes not closed that lie in a square |x|,|d| <= .001 about a spot (covered by the spot charts), for chart 71 in chart 48, for 17, 21, 22, 23 in the charts 138 to 141 and 18 to 20
#    (also the parts of these charts for which there is no run), or in a strip (function check of left_out.py: the image of the charts that follow the curves).
# Charts named after WORKDIR are taken away (a test: 48, 81 to 84, 86, 87, 92 to 95, 100 to 102, 112, 138 to 141 are noticed). driver.py uses the function chart.
import re,json,sys,os,collections
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); import left_out
J=json.load(open(os.path.join(HERE,'charts.json'))); GONE=set()
PL,PH=F(314159265358979,10**14),F(314159265358980,10**14); f=lambda v:F(str(v)); q=lambda x:F(x) if isinstance(x,str) else f(x)
def read(fn):
    runs=[]
    for l in open(fn):
        w=l.split()
        if w[0]=='run': runs.append(dict(r=[F(x) for x in w[1:5]],K=int(w[6]),worst=int(w[8]),n=int(w[14]),bad=[]))
        elif w[0]=='bad': runs[-1]['bad'].append([F(float(x)) for x in re.findall(r'[-+0-9.e]+(?=[,\]])',l)])
    for u in runs: assert len(u['bad'])==u['n'] and all(len(b)==4 for b in u['bad']) and u['worst']<=u['K']
    return runs
SP=[(0,F(1,5),F(5,6),(77,78,79,80)),(2,F(1,3),F(1,2),(81,82,83,84)),(0,F(1,3),F(1,2),(88,89,90,91)),(2,F(2,5),F(5,6),(92,93,94,95)),(0,F(1),F(1,3),(86,87,112)),(2,F(0),F(1,3),(100,101,102))]
def spot(k,b):
    n,fam,te,sg,_,_,_,e=J[k]
    if e['CH']!=7: return None
    ts=sorted(q(te)+sg*x for x in b[2:])
    for ff,t0,l,ks in SP:
        if ff==fam and not GONE&set(ks) and b[0]>=l*PH-F(1,1000) and b[1]<=l*PL+F(1,1000) and ts[0]>=t0-F(1,1000) and ts[1]<=t0+F(1,1000): return ks
def minus(R,rs):  # pieces of R outside the union of rs
    out=[R]
    for a,b,c,d in rs:
        n=[]
        for x0,x1,y0,y1 in out:
            if a>=x1 or b<=x0 or c>=y1 or d<=y0: n.append((x0,x1,y0,y1)); continue
            if a>x0:n.append((x0,a,y0,y1)); x0=a
            if b<x1:n.append((b,x1,y0,y1)); x1=b
            if c>y0:n.append((x0,x1,y0,c)); y0=c
            if d<y1:n.append((x0,x1,d,y1))
        out=n
    return out
def left(k,runs):  # parts of chart k not closed by any run
    n,fam,te,sg,L,T,_,e=J[k]; b1=f(L[1]); R=(f(L[0]),min(b1,PH) if e['CH']==7 else b1,f(T[0]),f(T[1])); out=[R]
    for u in sorted(runs,key=lambda u:len(u['bad'])):
        r=(u['r'][0],PH if e['CH']==7 and u['r'][1]>3 and u['r'][1]>=F('3.14159') else u['r'][1],*u['r'][2:])
        n2=[]
        for p in out:
            n2+=minus(p,[r])
            for b in u['bad']:
                x=(max(p[0],b[0]),min(p[1],b[1]),max(p[2],b[2]),min(p[3],b[3]))
                if x[0]<x[1] and x[2]<x[3]: n2.append(x)
        out=n2
    return out
def chart(k,runs):
    P=left(k,runs); rest=[]; how=collections.Counter()
    if k in(21,22): P=[b for p in P for b in ([(p[0],p[1],p[2],F(9,100)),(p[0],p[1],F(9,100),p[3])] if p[2]<F(9,100)<p[3] else [p])]
    for p in P:
        s=spot(k,p)
        if s: how['in the spot square of '+', '.join(map(str,s))]+=1; continue
        if k==71 and 48 not in GONE:   # t=1/2-T; chart 48: L in [.25,pi], t in [.3529,.401]
            t0,t1=F(1,2)-p[3],F(1,2)-p[2]
            if t0>=f(J[48][5][0]) and t1<=f(J[48][5][1]) and p[0]>=f(J[48][4][0]) and p[1]<=PL: how['in chart 48']+=1; continue
        x0,x1=p[0]**2,p[1]**2
        if k==17 and 138 not in GONE and PH-x1>=f(J[138][4][0]) and PL-x0<=f(J[138][4][1]) and x1*p[3]<=f(J[138][5][1]): how['in chart 138']+=1; continue
        if k==23 and 139 not in GONE and 2*PL/3+x0>=f(J[139][4][0]) and 2*PH/3+x1<=f(J[139][4][1]) and x1*p[3]<=f(J[139][5][1]): how['in chart 139']+=1; continue
        if k in(21,22):   # x/d=c(d)+-U^2 (c increasing): at |T|<=.0901: 141, 18/19, 20, 140
            d0,d1=p[2]**2,p[3]**2; c0,c1=PL/3/(1-d0/2)*2/2,PH/3/(1-d1/2); lo,hi=(c0+x0,c1+x1) if k==21 else (c0-x1,c1-x0)
            iv=[(f(J[j][4][0]),f(J[j][4][1]),f(J[j][5][0]),f(J[j][5][1]),j) for j in(18,19,20,140,141) if j not in GONE]
            iv=sorted(i for i in iv if i[2]<=p[2] and p[3]<=i[3]); z=lo
            for i in iv:
                if i[0]<=z: z=max(z,i[1])
            if z>=hi: how['in charts 18, 19, 20, 140, 141']+=1; continue
        if J[k][1]==0 and left_out.check(k,p,set()): how['in a strip']+=1; continue
        rest.append(tuple(round(float(v),7) for v in p))
    return rest,how
if __name__=='__main__':
    W=sys.argv[1]; GONE|=set(int(x) for x in sys.argv[2:]); left_out.GONE|=GONE; bad=n=0
    PLAN=json.load(open(os.path.join(HERE,'plan.json')))
    for k in sorted(int(k) for k in PLAN if PLAN[k]):
        if k in GONE: continue
        fn='%s/boxes/%d.txt'%(W,k); n+=1
        if not os.path.exists(fn): print(k,'NO LIST'); bad+=1; continue
        runs=read(fn); K=7 if J[k][1]==0 else 9
        if any(u['K']!=K for u in runs): print(k,'WRONG TARGET'); bad+=1; continue
        rest,how=chart(k,runs)
        if how or rest: print('%d runs %d; boxes not closed: %s %s'%(k,len(runs),', '.join('%d %s'%(v,a) for a,v in sorted(how.items())),('NOT COVERED %d parts '%len(rest)+str(rest[:4])) if rest else ''))
        bad+=bool(rest)
    print('charts used %d; with parts that are not covered: %d'%(n,bad)); print('RESULT','COVERED' if not bad else 'NOT COVERED'); sys.exit(1 if bad else 0)
