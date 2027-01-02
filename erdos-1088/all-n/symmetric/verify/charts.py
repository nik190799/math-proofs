# Three concentric regular k-gons A, B, C (orbits under w=exp(2 pi i/k)) in general position: runs box.cpp on a full atlas
# (main region + blow-ups of every coalescence B~A, C~B, C~0, ...).  "LEFT 0" on a line = no n-free triple in that chart.  Sections 5 and 6 of symmetric.md.
# usage: charts.py BOX n k [delta=.04] [hdiv=8] [only=regex]
# Exit code 0 only if: k>=7: every chart empty; k=6: left-overs are exactly the 24 listed triples (main), alpha and beta (other charts), cliques 1 and 0, V0 isolated.
import sys,subprocess,math,time,re
def arg(i,d): return type(d)(sys.argv[i]) if len(sys.argv)>i else d
BOX,n,k,D,HD,only=arg(1,''),arg(2,'5'),arg(3,7),arg(4,.04),arg(5,8.),arg(6,'')
D1=2.5*D; D3=1.7*(D1+D); DP=2.1*D; T=math.tan(math.pi/k)+1e-6; SE=1/math.cos(math.pi/k)+1e-6; t2=math.tan(math.pi/2/k)+1e-6
ATLAS=[]
class Ch:   # v: ranges; r: rings; f: factors (nonzero for honest triples); c: constraints >=0; H: skipped pieces (polys, delta), covered by other charts
    def __init__(s,name,v,r,f=(),c=(),H=(),h=None): s.name,s.v,s.r,s.f,s.c,s.H,s.h=name,list(v),list(r),list(f),list(c),list(H),h or D/HD; ATLAS.append(s)
    def args(s):
        a=[]
        for lo,hi in s.v: a+=["-v",repr(lo),repr(hi)]
        for x,y in s.r: a+=["-r",x+";"+y]
        for q in s.f: a+=["-f",q]
        for q in s.c: a+=["-c",q]
        for q,d in s.H: a+=["-H",";".join(q)+":"+repr(d)]
        return a
def blow(ch,idx,P,d,R=None,tag='',H=()):
    """blow-up of the stratum v_i=P_i (i in idx) of chart ch: covers |v_i-P_i|<=d.  One chart per dominating variable: v_i=P_i+s, v_j=P_j+s*w_j"""
    for i in idx:
        sub={}
        for j,l in enumerate("abcdef"[:len(ch.v)]): sub[l]=l if j not in idx else (f"({P[idx.index(j)]}+{l})" if j==i else f"({P[idx.index(j)]}+{'abcdef'[i]}*{l})")
        S=lambda q: re.sub(r'[a-f]',lambda m:sub[m.group(0)],q)
        v=[((-d,d) if j==i else (-1,1)) if j in idx else ch.v[j] for j in range(len(ch.v))]
        Ch(f"{ch.name}{tag}/{'abcdef'[i]}",v,[(S(x),S(y)) for x,y in ch.r],[S(q) for q in ch.f]+['abcdef'[i]]+['abcdef'[j] for j in idx if j!=i and 'abcdef'[j] in ch.f and P[idx.index(j)]=='0'],[],H)
U={'x':lambda s,m:(s,f"{s}*{m}"),'y':lambda s,m:(f"{s}*{m}",s)}   # direction (1,m) or (m,1)
sec=lambda a,b: [f"T*{a}-{b}+0.000001",f"T*{a}+{b}+0.000001"]
near=lambda p,q,x,y,d: ((f"{p}-({x})",f"{q}-({y})"),d)
def rot(x,y,j): return (f"C1*({x})-S1*({y})",f"S1*({x})+C1*({y})") if j>0 else (f"C1*({x})+S1*({y})",f"C1*({y})-S1*({x})")
A=("1","0"); disk="1-a*a-b*b"
Ch('main',[(0,1),(-T,T),(0,1),(-T,T)],[A,("a","b"),("c","d")],[],[disk,"a*a+b*b-c*c-d*d"]+sec('a','b')+sec('c','d'),
   [near('a','b','1','0',D),near('c','d','1','0',D),near('c','d','0','0',D)]+[near('c','d',x,y,D) for x,y in [('a','b'),rot('a','b',1),rot('a','b',-1)]])
far=[near('a','b','1','0',D1),near('a','b','0','0',D1)]
for t,u in U.items():
    s,m=u('c','d')
    # C is nearest to w^j B; the hole of 'main' is a square in the frame of A, so turned by w^-j only |C-w^jB|<=D*sqrt2 is known: range 1.5D, constraint |.|^2<=2D^2(+)
    Ch('C~B.'+t,[(0,1),(-T,T),(-1.5*D,1.5*D),(-1,1)],[A,("a","b"),(f"a+{s}",f"b+{m}")],["c"],[disk,f"a*a+b*b-(a+{s})*(a+{s})-(b+{m})*(b+{m})",f"{2*D*D+1e-5:.9f}-c*c-c*c*d*d"]+sec('a','b'),far,D/32 if k>6 else None)
    Ch('B~A.'+t,[(0,1),(-T,T),(-D,D),(-1,1)],[A,(f"1+{s}",m),("a","b")],["c"],[disk]+sec('a','b'),far)
Ch('C~0',[(0,1),(-T,T),(0,D),(-T,T)],[A,("a","b"),("c","c*d")],["c"],[disk]+sec('a','b'),far+[((disk,),D)])
# C~0 and |B| close to |A|: A=(1,-t), B=(1-e)(1,t), C=s(1,m); e against s (e=0 is honest, so the ratio e/s is not a factor)
Ds=1.35*D
for t,(e,s,f) in {'e<s':('a*c','a',["a"]),'s<e':('a','a*c',["a","c"])}.items():
    Ch('C~0,|B|=|A|.'+t,[(0,Ds),(-T,T),(-1,1),(-t2,t2)],[("1","-d"),(f"1-{e}",f"d-d*{e}"),(s,f"{s}*b")],f,[],[(("d",),D1/3)])
# B~A and C~0.  B-A mostly radial:
c1=Ch('B~A rad,C~0.small1',[(0,D1),(-T,T),(-1,1),(-1,1)],[A,("1+a*c","a*c*d"),("a","a*b")],["a","c"])
c2=Ch('B~A rad,C~0.small2',[(-D1,D1),(-T,T),(-1,1),(-1,1)],[A,("1+a","a*d"),("a*c","a*c*b")],["a","c"])
# B-A mostly tangential: A=(1,-t), B=(1-t*eta)(1,t), C=s(1,m); eta=d
def tang(t,s): return [("1","-"+t),(f"1-{t}*d",f"{t}-{t}*{t}*d"),(s,s+"*b")]
c3=Ch('B~A tan,C~0.t<s',[(0,1.3*D1),(-T,T),(-1,1),(-2.5,2.5)],tang('a*c','a'),["a","c"])
c4=Ch('B~A tan,C~0.s<t',[(-D1,D1),(-T,T),(-1,1),(-2.5,2.5)],tang('a','a*c'),["a","c"],[],[(("c","d"),D)])
c5=Ch('B~A tan,C~0,|B|=|A|.e<s',[(-D,D),(-T,T),(-1,1),(-D1,D1)],[("1","-d"),("1-d*a*c","d-d*d*a*c"),("d*a","d*a*b")],["a","d"])
c6=Ch('B~A tan,C~0,|B|=|A|.s<e',[(-D,D),(-T,T),(-1,1),(-D1,D1)],[("1","-d"),("1-d*a","d-d*d*a"),("d*a*c","d*a*c*b")],["a","c","d"])
Ch('B,C~0',[(0,D1),(-T,T),(0,SE),(-T*SE,T*SE)],[A,("a","a*b"),("a*c","a*d")],["a"],["1+b*b-c*c-d*d"]+sec('c','d'),[near('c','d','0','0',D)]+[near('c','d',x,y,D) for x,y in [('1','b'),rot('1','b',1),rot('1','b',-1)]])
Ch('B,C~0,C<<B',[(0,D1),(-T,T),(0,D),(-T,T)],[A,("a","a*b"),("a*c","a*c*d")],["a","c"])
for t,u in U.items():
    s,m=u('a*c','d'); Ch('B,C~0,C~B.'+t,[(0,D1),(-T,T),(-1.5*D,1.5*D),(-1,1)],[A,("a","a*b"),(f"a+{s}",f"a*b+{m}")],["a","c"])
    s,m=u('a','b'); Ch('A,B,C.'+t,[(-D3,D3),(-1,1),(-1.42,1.42),(-1.42,1.42)],[A,(f"1+{s}",m),("1+a*c","a*d")],["a"],[],[near('c','d','0','0',D),near('c','d',*(('1','b') if t=='x' else ('b','1')),D)])
    for t2_,u2 in U.items():
        s2,m2=u2('a*c','d'); Ch('A,B,C.C~A.'+t+t2_,[(-D3,D3),(-1,1),(-DP,DP),(-1,1)],[A,(f"1+{s}",m),(f"1+{s2}",m2)],["a","c"])
# k=6: the 25-point set contains the triple A=1, B=(S1,1/2) (30 deg), C=(1/2,1-S1) (ratio .5176, 15 deg): show it is isolated within .01
if k==6 and n=='5': blow(ATLAS[0],[0,1,2,3],["S1","0.5","0.5","1-S1"],.01,tag='.unique')
# ---- run.  Left-over boxes (k=6 only) are enclosed by interval evaluation of the rings and must be alpha or beta.
import tempfile,os,itertools,cmath; NAMES=[]
class I:
    def __init__(s,l,h=None): s.l,s.h=l,(l if h is None else h)
    def o(x): return x if isinstance(x,I) else I(x)
    def __add__(s,t): t=I.o(t); return I(s.l+t.l-1e-15,s.h+t.h+1e-15)
    __radd__=__add__
    def __neg__(s): return I(-s.h,-s.l)
    def __sub__(s,t): return s+(-I.o(t))
    def __rsub__(s,t): return I.o(t)+(-s)
    def __mul__(s,t): t=I.o(t); p=[s.l*t.l,s.l*t.h,s.h*t.l,s.h*t.h]; return I(min(p)-1e-15,max(p)+1e-15)
    __rmul__=__mul__
    def mag(s): return max(abs(s.l),abs(s.h))
def kind(c,x,h):   # alpha: some X with |X-A|<=.15 and |Y|<=.15 ; beta: |C-B|<=.06, |B-A/2|<=.02   (A = first ring, |A|>=1)
    env={**dict(zip("abcdef",[I(p-q,p+q) for p,q in zip(x,h)])),"T":math.tan(math.pi/k),"C1":math.cos(2*math.pi/k),"S1":math.sin(2*math.pi/k)}
    R=[[I.o(eval(q,env)) for q in r] for r in c.r]; d=lambda P,Q,f=1: math.hypot((P[0]-Q[0]*f).mag(),(P[1]-Q[1]*f).mag()); O=[I(0),I(0)]
    for X,Y in ((R[1],R[2]),(R[2],R[1])):
        if d(X,R[0])<=.15 and d(Y,O)<=.15: return 'alpha'
    return 'beta' if d(R[2],R[1])<=.06 and d(R[1],R[0],.5)<=.02 else 'OTHER'
def cliques(M):  # cliques: 4 and 5 rings all of whose triples lie in the list
    w=cmath.exp(1j*math.pi/3); dist=lambda p,q: min(abs(p-q*w**i) for i in range(6)); pos=[]
    print("  listed triples",len(M)," least |C|/|A| %.4f"%min(abs(y) for x,y in M)," least distance of two rings %.4f"%min(min(dist(1,x),dist(1,y),dist(x,y)) for x,y in M))
    for x,y in M:
        for z in (x,y):
            if all(dist(z,p)>1e-3 for p in pos): pos.append(z)
    E={frozenset((min(range(len(pos)),key=lambda i:dist(pos[i],z)) for z in m)) for m in M}; out=[]
    for r in (3,4):
        cl=[q for q in itertools.combinations(range(len(pos)),r) if all(frozenset(e) in E for e in itertools.combinations(q,2))]; out.append(len(cl))
        print(f"  sets of {r+1} rings with all triples (containing the largest ring A=1) in the list:",len(cl),[[(round(abs(pos[i]),5),round(math.degrees(cmath.phase(pos[i])),3)) for i in q] for q in cl])
    return len(M)==24 and out==[1,0]
if __name__=="__main__":
    bad=0; fd,LF=tempfile.mkstemp(); os.close(fd); tot=0
    for c in ATLAS:
        if only and not re.search(only,c.name): continue
        six=k==6 and n=='5'; t0=time.time(); open(LF,'w').close()
        o=subprocess.run([BOX,n,str(k),repr(1e-5 if six and c.name=='main' else c.h)]+c.args()+["-m","20000000","-o",LF],capture_output=True,text=True); l=o.stdout.split('\n')
        fin=o.returncode==0 and 'stack 0,' in l[0]; ok=fin and ' LEFT 0 ' in l[0]; note=''; tot+=int((re.findall(r'boxes (\d+)',l[0]) or [0])[0])
        if fin and not ok and six and 'unique' not in c.name:
            if c.name=='main': ok=cliques([(complex(*map(float,q.split()[1:3])),complex(*map(float,q.split()[3:5]))) for q in l if 'near' in q])
            else:
                X=[list(map(float,q.split())) for q in open(LF)]; m=len(c.v); ks=[kind(c,x[:m],x[m:]) for x in X]; note=' '.join(f"{q}:{ks.count(q)}" for q in sorted(set(ks))); ok=len(X)>0 and 'OTHER' not in ks
        bad+=not ok; NAMES.append(f"charts k={k} {c.name}: "+('NOT CLOSED' if not ok else 'empty' if ' LEFT 0 ' in l[0] else 'listed boxes left'))
        print(f"{c.name:30s} {time.time()-t0:5.1f}s",l[0],note,'' if ok else '*** NOT CLOSED '+o.stderr.strip()); sys.stdout.flush()
    os.remove(LF)
    if os.environ.get('CHARTS'): open(os.environ['CHARTS'],'w').write('\n'.join(NAMES)+'\n')      # one line for every chart that was run
    print(f"k={k} n={n}: {len(ATLAS)} charts, {tot} boxes:","CHARTS OK" if bad==0 else f"{bad} charts NOT CLOSED"); sys.exit(bad>0)
