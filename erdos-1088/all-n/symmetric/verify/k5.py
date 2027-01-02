# k = 5: five concentric regular pentagons always contain five points with ten different distances.  Section 7 of symmetric.md.
# usage: k5.py BOX A|B|D|cover|zero [...]     exit code 0 and CLOSED only if the part is closed.  BOX is the compiled box.cpp
#  A                 five pentagons of one class (common mirror axes)
#  B                 three pentagons of one class and one of another class
#  D [LIST]          three pentagons of three classes: finite list, written to LIST; all ways to glue two listed triples along a common pair
#  cover             random configurations (gaps log-uniform in 1e-8..1) lie in the sorted chart that the text assigns to them
#  zero i m          the zero decisions of box.cpp in the charts with constants, repeated with 70 digits (charts i, i+m, i+2m, ...)
# Charts: the quantities that may become small (gaps between projections to the axis, heights over it) are sorted by size: 1, a, ab, abc, abcd with a,b,c,d in [0,1].
# If the environment variable CHARTS is set, the name of every finished chart is written to that file, and whether boxes are left (allowed only in the sorted charts of D: they form the list).
import sys,subprocess,itertools,time,re,math,cmath,tempfile,os,random
BOX=sys.argv[1]; MODE=sys.argv[2]; L="abcdef"; PI=math.pi; G=(1+5**.5)/2; TOT=[0]; t0=time.time(); NAMES=[]
LF=tempfile.mkstemp()[1]; Z=("0",0.); V=lambda x:(repr(x),x)
class Ch:
    def __init__(s,nm,v,r,f=(),c=(),H=()): s.nm,s.v,s.r,s.f,s.c,s.H=nm,list(v),list(r),list(f),list(c),list(H)
def run(c,h,mx=300000,soft=False):      # boxes left
    a=[]
    for lo,hi in c.v: a+=["-v",repr(lo),repr(hi)]
    for x,y in c.r: a+=["-r",x+";"+y]
    for q in c.f: a+=["-f",q]
    for q in c.c: a+=["-c",q]
    for q,d in c.H: a+=["-H",";".join(q)+":"+repr(d)]
    open(LF,'w').close(); p=subprocess.run([BOX,"5","5",repr(h)]+a+["-m",str(mx),"-o",LF],capture_output=True,text=True)
    if soft and 'unclear' in p.stderr: return None
    if p.returncode or 'stack 0,' not in p.stdout: print("*** chart failed",c.nm,p.stderr,p.stdout[:200]); sys.exit(1)
    n=len(c.v); X=[list(map(float,q.split())) for q in open(LF)]; TOT[0]+=int(re.search(r'boxes (\d+)',p.stdout).group(1))
    return [[(x[i]-x[n+i]-1e-13,x[i]+x[n+i]+1e-13) for i in range(n)] for x in X]
def blow(c,P,d):
    """P: {variable: (string,value)}; covers |v_j-P_j|<=d, j in P: one chart for each dominating variable i and sign, v_i=P_i+-s, v_j=P_j+s*w_j; s is a factor"""
    out=[]
    for i in sorted(P):
        for sg in (1,-1):
            if sg==1 and P[i][1]>=c.v[i][1]-1e-12 or sg==-1 and P[i][1]<=c.v[i][0]+1e-12: continue
            sub={l:l for l in L}; v=list(c.v)
            for j in P:
                if j==i: sub[L[j]]=f"({P[j][0]}{'+' if sg>0 else '-'}{L[i]})"; v[j]=(0.,d)
                else: sub[L[j]]=f"({P[j][0]}+{L[i]}*{L[j]})"; v[j]=(0. if P[j][1]<=c.v[j][0]+1e-12 else -1.,0. if P[j][1]>=c.v[j][1]-1e-12 else 1.)
            S=lambda q: re.sub(r'[a-f]',lambda m:sub[m.group(0)],q); f=[]
            for q in c.f:
                if len(q)==1 and L.index(q) in P and P[L.index(q)][1]==0: f+=[q] if L.index(q)!=i else []
                else: f.append(S(q))
            out.append(Ch(c.nm+f"/{L[i]}{'+' if sg>0 else '-'}",v,[(S(x),S(y)) for x,y in c.r],f+[L[i]],[S(q) for q in c.c]))
    return out
def hole(P,d): return ([f"{L[i]}-{p[0]}" for i,p in P.items()],d)
mon=lambda w:'*'.join(w) if w else '1'          # monomials are words: '', 'a', 'ab', ...
psum=lambda ws:'+'.join(map(mon,ws))
BLOWN_A='2:04132 2:04312 2:13042 2:13402 2:31042 2:31402 2:40132 2:40312'.split()     # the eight charts of A that need the two points of PA
def words(p): g=['']*len(p); [g.__setitem__(i,L[:r]) for r,i in enumerate(p)]; return g
# ---------------- A: 0 and x_1<..<x_5, z of them negative (z<=2 after x->-x)
def chartsA():
    for z in range(3):
        for p in itertools.permutations(range(5)):
            g=words(p); X=[('-('+psum(g[j:z])+')') if j<z else psum(g[z:j]) for j in range(6) if j!=z]
            yield Ch(f"{z}:{''.join(map(str,p))}",[(0.,1.)]*4,[(x,"0") for x in X],list("abcd"))
PA=({0:V(1.),1:V(1/G),2:V(1.),3:Z},{0:V(1.),1:Z,2:V(1.),3:Z})
# ---------------- B (n=3): X's on the axis, Y=(y,q), 0<y, 0<q<=y tan 18 (rotation by 36 and reflection); last gaps X-Y may honestly be 0
T18=math.tan(PI/10); SL=1e-5
def chartsB(n):
    for s in sorted({''.join(s) for s in itertools.permutations('X'*n+'0Y')}):
        o,y=s.index('0'),s.index('Y'); m=n+1
        if o>y: continue
        for p in itertools.permutations(range(m+1)):      # index m: the height q
            g=words(p); pos=[('-('+psum(g[j:o])+')') if j<o else psum(g[o:j]) for j in range(m+1)]; soft=lambda i:i<m and {s[i],s[i+1]}=={'X','Y'}
            r=m
            while r>=0 and soft(p[r]): r-=1
            if m-r==2: r+=1                               # both gaps X-Y, Y-X' last: their sum is X'-X != 0, so the larger one is > 0
            t=g[o:y]+[g[m]]; k=min(map(len,t)); yield Ch(s+':'+''.join(map(str,p)),[(0.,1.)]*m,[(pos[y],mon(g[m]))]+[(pos[j],"0") for j in range(m+1) if s[j]=='X'],L[:r],[f"{T18+SL!r}*({psum([w[k:] for w in t[:-1]])})-{mon(t[-1][k:])}"])
def pointsB():
    c18,t9=math.cos(PI/10),math.tan(PI/20); p1={0:V(c18),1:V(T18),2:V(t9),3:Z}; p2={0:V(c18),1:V(T18),2:Z,3:V(1.)}; p3={0:V(T18),1:V(t9),2:Z,3:V(1.)}
    PT={'X0XYX:02431':p1,'XX0YX:02431':p1,'XX0XY:03412':p2,'XX0XY:03421':p2,'X0XYX:24301':p3,'X0XYX:24310':p3}
    return PT
# ---------------- D: A on the axis, B=+-(b,hB), C=+-(c,-hC), angles in (0,24], sum <= 24 (the largest of the three gaps mod 36 is left out); projections sorted
T24=math.tan(PI*24/180)
def chartsD():
    for ra in range(3):                                   # rank of A; B is the smaller one of the others (reflection)
        oth=[i for i in range(3) if i!=ra]; who={ra:'A',oth[0]:'B',oth[1]:'C'}
        for p in itertools.permutations(range(5)):        # 0,1,2: gaps 0-first-second-third; 3,4: heights of B, C
            g=words(p); pos={who[i]:g[:i+1] for i in range(3)}; h={'B':g[3],'C':g[4]}; r=4
            while r>=0 and p[r] in (1,2): r-=1
            S,H,con={},{},[]
            for q in 'BC':
                k=min(map(len,pos[q]+[h[q]])); S[q]='('+psum([w[k:] for w in pos[q]])+')'; H[q]=mon(h[q][k:]); con.append(f"{T24+SL!r}*{S[q]}-{H[q]}")
            con.append(f"{T24+SL!r}*{S['B']}*{S['C']}-{H['B']}*{S['C']}-{H['C']}*{S['B']}"); hl=[]
            if p[0]==1:   # hole: first ring tiny (projection <= .08, the others >= 1), |second|^2-|third|^2 in [-.08,.08]: tube M2
                sq=lambda q:f"(({psum(pos[q])})*({psum(pos[q])})"+('' if q=='A' else f"+{mon(h[q])}*{mon(h[q])}")+')'
                hl=[([mon(g[0]),sq(who[1])+'-'+sq(who[2])],.08)]
            for sb,sc in itertools.product((1,-1),repeat=2):
                n=lambda s,t:t if s>0 else f"-({t})"
                yield Ch(f"{ra}:{''.join(map(str,p))}:{'+' if sb>0 else '-'}{'+' if sc>0 else '-'}",[(0.,1.)]*4,[(psum(pos['A']),'0'),(n(sb,psum(pos['B'])),n(sb,mon(h['B']))),(n(sc,psum(pos['C'])),n(-sc,mon(h['C'])))],L[:r],con,hl)
def pointsD():
    # limits with a tiny or aligned pair, as points of the charts (a,b,c,d); the point itself is never honest (a*b*c=0 or d = height of a ring that becomes aligned = 0), so the distance s to it is a factor
    PT={}; T36,S36,ig,q=math.tan(PI/5),1/(2*math.sin(PI/5)),1/G,.20905692653530694
    def pt(names,*v): [PT.setdefault(m,[]).append({i:V(float(x)) if x else Z for i,x in enumerate(v)}) for m in names.split()]
    pt('0:10234:+- 2:10243:--',2/5**.5,.5,T36,0)                                        # 1, -1/g^2 on one axis and a third ring at r=.8208 (a 5-free triple of two classes)
    s72=math.sin(2*PI/5); pt('0:12043:-+ 1:12043:--',G/2,4-2*G,s72,0); pt('0:14203:-- 1:14203:-+',s72,T36,2/5**.5,0)                  # 1 and two rings on one axis, r=.6479, .2475 (5-free triple of two classes)
    pt('0:01342:++ 0:01432:++ 2:02341:++ 2:02431:++',0,T36,1,0); pt('0:03412:++ 0:04312:++ 2:03421:++ 2:04321:++',0,1,T18,0)      # three rings in one point
    pt('0:03421:++ 2:04312:++',0,ig,S36,ig); pt('0:04132:++ 2:03241:++',0,S36,T36,S36)                                            # the same
    pt('0:10342:++ 0:10432:++',q/(1-q),0,1,0); pt('0:10342:-- 0:10432:-- 2:20341:-- 2:20431:--',ig,0,1,0)                         # two rings in one point, the third on the same axis:
    pt('2:02341:++ 2:02431:++',.9562952014676114,0,1,0); pt('2:02341:-- 2:02431:--',.8270909152852015,0,1,0); pt('2:02341:-- 2:02431:--',.3382612127177165,0,1,0)   # ratio = root of r^2-2cr+1-s^2
    return PT
def chartsM2():   # tube M2: A=1, B=+-(1+h)e^{it}, 0<=h<=.1, 0<t<=18 (swap A,B), C tiny of any direction.  u=tan(t/2), v=tan(direction/2); all scaled by 1+u^2
    t18,s18,c18,t9=math.tan(PI/10),math.sin(PI/10),math.cos(PI/10),math.tan(PI/20); d=.1; u0=.04
    R=lambda m,e,h,u,v:[(f"1+({u})*({u})","0"),(f"{m}(1+{h})*(1-({u})*({u}))",f"{m}(1+{h})*2*({u})"),(f"{e}*(1-({v})*({v}))*(1+({u})*({u}))",f"{e}*2*({v})*(1+({u})*({u}))")]
    F=lambda u,v:[v,f"{v}-{t18!r}",f"{v}+{t18!r}",f"{v}-{u}",f"{c18!r}*({v}-{u})-{s18!r}*(1+{v}*{u})",f"{c18!r}*({v}-{u})+{s18!r}*(1+{v}*{u})"]   # C not aligned with A, B
    for m in ('','-'): yield from blow(Ch('M2'+m,[(0,d),(0,d),(0 if m else u0,t9+SL),(-t18,t18)],R(m,'a','b','c','d'),['a','c']+F('c','d')),{0:Z,1:Z},d)
    for o in itertools.permutations('ehu'):
        q=dict(zip(o,('a','a*b','a*b*c'))); yield Ch('M20'+''.join(o),[(0,d if o[0]!='u' else u0),(0,1),(0,1),(-t18,t18)],R('',q['e'],q['h'],q['u'],'d'),(['a','b','c'] if o[2]!='h' else ['a','b'])+F(q['u'],'d'))
def groups(X,g):
    out=[]
    for x in X:
        hit=[o for o in out if all(a[0]<=q[1]+g and q[0]<=a[1]+g for a,q in zip(o,x))]; out=[o for o in out if not any(o is z for z in hit)]
        out.append([(min([x[i][0]]+[o[i][0] for o in hit]),max([x[i][1]]+[o[i][1] for o in hit])) for i in range(len(x))])
    return out
def shrink(c,h,out,skip=lambda c,b:False):   # isolated points: subdivide on, group by group, down to 3e-6
    X=[b for b in run(c,h) if not skip(c,b)]
    for bb in groups(X,h/4):
        if h<3e-6: out.append((c,bb))
        else: shrink(Ch(c.nm,[(max(l,v[0]),min(u,v[1])) for (l,u),v in zip(bb,c.v)],c.r,c.f,c.c,c.H),h/5,out,skip)
def rings(c,x): e=dict(zip(L,x)); return [complex(eval(p,e),eval(q,e)) for p,q in c.r]
W5=[cmath.exp(2j*PI*i/5) for i in range(5)]; dist=lambda p,q:min(abs(p-q*u) for u in W5)
def gap(R):  # largest g such that some 5-set has all squared distances apart by g (largest radius 1)
    m=max(map(abs,R)); P=[z/m*u for z in R for u in W5]; best=0
    for g in (.03,.02,.01,.005,.002,.001,.0005):
        def rec(ch,ds,st):
            if len(ch)==5: return True
            for a in range(st,len(P)):
                if not ch and a%5: continue
                nd=[abs(P[a]-P[b])**2 for b in ch]; s=sorted(ds+nd)
                if all(y-x>g for x,y in zip(s,s[1:])) and rec(ch+[a],ds+nd,a+1): return True
            return False
        if rec([],[],0): return g
    return 0
def log(c,left): NAMES.append(f"k5 {MODE} {c.nm}: {'empty' if left==0 else 'boxes left'}"); return left
def done(ok,txt):
    os.remove(LF)
    if os.environ.get('CHARTS'): open(os.environ['CHARTS'],'w').write('\n'.join(NAMES)+'\n')
    print(f"k5 {MODE}: {txt}; {TOT[0]} boxes, {time.time()-t0:.0f} s:","CLOSED" if ok else "NOT CLOSED"); sys.exit(not ok)
def zeros(charts,exact=False):    # every coefficient of every difference, before and during the exact divisions, recomputed with 70 digits: < 1e-55 or > 1e-6 in absolute value, else exit 1
    import decimal; from decimal import Decimal as De; decimal.getcontext().prec=70; o=De(1); r5=De(5).sqrt(); g=(1+r5)/2; c36=g/2; s36=(1-c36*c36).sqrt(); c72=1/g/2; s72=(1-c72*c72).sqrt()
    c18,s18=s72,c72; T18m=s18/c18; t9=(1-c18)/s18; T36m=s36/c36; root=lambda c,s2,sg:c+sg*(c*c-1+s2).sqrt()     # r^2-2cr+1-s2=0
    c144=-c36; S1,S2=2-2*c72,2-2*c144                                                    # squares of side and diagonal
    q=root(c144,S1,1); cand=[1/g,c18,s18,T18m,t9,2/r5,T36m,g/2,4-2*g,s72,1/(2*s36),q/(1-q)]
    cand+=[abs(root(c,s2,sg))+d for c in (c72,c144) for s2 in (S1,S2) for sg in (1,-1) if c*c-1+s2>0 for d in (0,-1)]; seen={}
    def num(t):
        if exact: return De(t)
        if t not in seen:
            v=float(t); X=[c for c in cand if abs(float(c)-v)<1e-14] if v!=int(v) and v not in (.5,) else [De(t)]
            if not X: print('unknown constant',t); sys.exit(1)
            seen[t]=X[0]
        return seen[t]
    worst=[De(0),De(9)]
    def cl(p):
        for m in list(p):
            v=abs(p[m])
            if v<De('1e-6'):
                if v>De('1e-55'): print('unclear',v); sys.exit(1)
                worst[0]=max(worst[0],v); del p[m]
            else: worst[1]=min(worst[1],v)
        return p
    class Q:
        def __init__(s,d): s.d=d
        def __add__(s,t,k=1):
            r=dict(s.d)
            for m,v in t.d.items(): r[m]=r.get(m,De(0))+k*v
            return Q(cl(r))
        def __sub__(s,t): return s.__add__(t,-1)
        def __neg__(s): return Q({m:-v for m,v in s.d.items()})
        def __mul__(s,t):
            r={}
            for m,v in s.d.items():
                for n,u in t.d.items(): k=tuple(map(sum,zip(m,n))); r[k]=r.get(k,De(0))+v*u
            return Q(cl(r))
    con=lambda v:Q(cl({(0,)*6:v})); va={l:Q({tuple(int(i==j) for j in range(6)):o}) for i,l in enumerate(L)}
    def P(t): return eval(re.sub(r'\d+\.?\d*(?:e-?\d+)?',lambda m:f"K('{m.group(0)}')",t),dict(va,K=lambda t:con(num(t))))
    def div(a,f):
        R=dict(a.d); lf=max(f.d); q={}
        while R:
            l=max(R); m=tuple(x-y for x,y in zip(l,lf))
            if min(m)<0: return None
            c=R[l]/f.d[lf]; q[m]=c; R=(Q(R)-Q({m:c})*f).d; R.pop(l,None)
        return Q(q)
    CO=[o,c72,c144,c144,c72]; SI=[De(0),s72,s36,-s36,-s72]; n=0
    for c in charts:
        n+=1; R=[(P(x),P(y)) for x,y in c.r]; F=[P(q) for q in c.f]; S=[]
        for r in range(len(R)):
            for s in range(r+1):
                (x,y),(u,v)=R[r],R[s]; n2=x*x+y*y+u*u+v*v; re_=x*u+y*v; im=x*v-y*u
                for d in range(r==s,5):
                    z=n2-re_*con(2*CO[d])+im*con(2*SI[d])
                    if all((z-w).d for w in S): S.append(z)
        for i in range(len(S)):
            for j in range(i):
                z=S[i]-S[j]; go=True
                while go:
                    go=False
                    for f in F:
                        w=div(z,f)
                        if w is not None: z=w; go=True
    return n,float(worst[0]),float(worst[1])
if MODE=='A':
    P1,P2=PA; n=b=left=0   # limits: two 10-gons and a fifth pentagon shrinking to O
    for c in chartsA():
        n+=1
        l=len(run(c,.005))
        if (l>0)!=(c.nm in BLOWN_A): left+=1
        if l:
            b+=1; c.H=[hole(P1,.02),hole(P2,.02)]; l=len(run(c,.002)); left+=l
            for P in (P1,P2): left+=sum(log(q,len(run(q,.005))) for q in blow(c,P,.02))
        log(c,l)
    done(left==0 and n==360 and b==8,f"{n} charts, {b} with two blown-up points, left {left}")
if MODE=='B':
    PT=pointsB(); n=b=left=0   # limits: 1,-1 or 1,e^{18 i} and pentagons shrinking to O
    for c in chartsB(3):
        n+=1
        if c.nm in PT: b+=1; P=PT[c.nm]; c.H=[hole(P,.06)]; left+=log(c,len(run(c,.002)))+sum(log(q,len(run(q,.01))) for q in blow(c,P,.06))
        else: left+=log(c,len(run(c,.005)))
    done(left==0 and n==1200 and b==6,f"{n} charts, {b} with a blown-up point, left {left}")
if MODE=='D':
    lm=sum(log(c,len(run(c,.01))) for c in chartsM2()); ISO=[]; n=0
    PT=pointsD()
    npt=0
    for c in chartsD():
        n+=1
        for P in PT.get(c.nm,()): npt+=1; c.H.append(hole(P,.02)); lm+=sum(log(q,len(run(q,.01))) for q in blow(c,P,.02))
        z=len(ISO); shrink(c,.01,ISO); log(c,len(ISO)-z)
    T=[]; sh=[]; E=0
    for c,bb in ISO:
        R=rings(c,[(u+v)/2 for u,v in bb]); m=max(R,key=abs); R=[z/m for z in R]; err=max(abs(a/b-1)*abs(b) for x in itertools.product(*bb) for a,b in zip([z/m for z in rings(c,x)],R)); E=max(E,err)
        for s in (0,1):
            Q=[z.conjugate() for z in R] if s else R
            if not any(all(dist(a/m2,b)<2e-5 for a,b in zip(pq,S)) for S in sh for pq in itertools.permutations(Q) for m2 in (pq[0]/S[0]*W5[i] for i in range(5))): sh.append(Q) if not s else None
            for Y,Zz,X in itertools.permutations(Q): T.append((Zz/Y,X/Y))
    md=min(min(dist(1,z),dist(1,x),dist(z,x))/max(1,abs(z),abs(x)) for z,x in T)
    print(f" triples without common axes: {n} charts, {npt} blown-up points and tube M2 left {lm}, {len(ISO)} boxes of size 3e-6, {len(sh)} up to similarity and reflection; least distance of two rings {md:.3f} (largest radius 1)")
    for S in sh: S=sorted(S,key=lambda z:-abs(z)); print("   "+'  '.join(f"{abs(z/S[0]):.6f} @{(math.degrees(cmath.phase(z/S[0]))+36)%72-36:.4f}" for z in S[1:]))
    if len(sys.argv)>3: open(sys.argv[3],'w').writelines(' '.join(repr(v) for z in S for v in (abs(z),cmath.phase(z)))+'\n' for S in sh)
    # gluing: Y=1, Z common (tolerance 4e-3 * size); X1, X2
    c4=same=0; ming=9; bad=[]
    for z,x in T:
        for z2,x2 in T:
            if dist(z,z2)<4e-3*max(1,abs(z)):
                u=min(W5,key=lambda w:abs(z-z2*w)); y=x2      # rings are sets: no turning needed
                if dist(x,y)<2e-2*abs(x): same+=1; continue
                c4+=1; g=gap([1,z,x,y]); ming=min(ming,g); 
                if g==0: bad.append((z,x,y))
    need=16*E*(1+1/min(min(abs(z),abs(x)) for z,x in T))   # position error <= E(1+ratio) at largest radius 1, squared distances 4 times that, differences 8 times, *2 for safety
    # X1, X2 close to each other: not aligned -> impossible (least distance above); aligned: X2=X1(1+e), e a factor, local box around every listed triple
    loc=0; w=2e-3; f=lambda v,o:f"{round(v,3)+o:.5f}"; LC=[]
    def local(P,D,nm):   # rings 1, P0, P1 (1 the largest), ring D doubled; centre rounded to .001 and moved by o, so that no coefficient is accidentally near 0 (the zero test of box.cpp would stop)
        for o in (.00037,.00041,.00029,.00023,.00043):
            k=[f(v,o+.00002*i) for i,v in enumerate((P[0].real,P[0].imag,P[1].real,P[1].imag))]; R=[("1","0"),(k[0]+"+a",k[1]+"+b"),(k[2]+"+c",k[3]+"+d")]
            c=Ch(nm,[(-w,w)]*4+[(-.03,.03)],R+[(f"({R[D][0]})*(1+e)",f"({R[D][1]})*(1+e)")],["e"]); X=run(c,5e-4,soft=True)
            if X is not None: LC.append(c); return log(c,len(X))
        return 1
    for i,S in enumerate(sh): S=sorted(S,key=lambda v:-abs(v)); loc+=sum(local((S[1]/S[0],S[2]/S[0]),j,f'local {i+1} ring {j+1}') for j in range(3))
    nz,w0,w1=zeros(LC,True); print(f" doubled rings: {nz} local charts; 70 digits: largest 'zero' {w0:.0e}, smallest nonzero coefficient {w1:.1e}")
    done(lm==0 and n==1440 and npt==30 and len(sh)==56 and nz==168 and not bad and c4>0 and loc==0 and md>.05 and ming>need and E<5e-4,f"gluings {c4}, least gap of a rainbow 5-set {ming} (needed {need:.1e}), without one {len(bad)}; doubled rings left {loc}")
if MODE=='cover':
    rnd=random.Random(5); CH={('A',c.nm):c for c in chartsA()}; CH.update({('B',c.nm):c for c in chartsB(3)}); CH.update({('D',c.nm):c for c in chartsD()}); used=set(); bad=[]
    lg=lambda:10**(-8*rnd.random()); N=60000; ev={}
    def E(q,x):
        if q not in ev: ev[q]=compile(q,q,'eval')
        return eval(ev[q],dict(zip(L,x)))
    def reals(n):   # numbers with multi-scale gaps
        X=[0.]
        while len(X)<n+1: y=rnd.choice(X)+rnd.choice((1,-1))*(lg() if rnd.random()<.6 else rnd.random()); X+=[y] if min(abs(y-x) for x in X)>1e-9 else []
        return X[1:]
    def params(s): o=sorted(range(len(s)),key=lambda i:-s[i]); q=[s[i] for i in o]; return ''.join(map(str,o)),[q[i+1]/q[i] for i in range(len(q)-1)]
    def test(kind,nm,x,Zs):
        c=CH.get((kind,nm)); used.add((kind,nm)); ok=c is not None and all(-1e-12<=v<=1+1e-12 for v in x) and all(E(q,x)>=-1e-7 for q in c.c)
        if ok: R=[complex(E(p,x),E(q,x)) for p,q in c.r]; m=max(map(abs,R)); M=max(map(abs,Zs)); ok=any(all(dist(a/m,b/M*W5[i])<1e-6 for a,b in zip(sorted(R,key=abs),sorted(Zs,key=abs))) for i in range(5)) or len(R)==3 and any(all(dist(a/m,b/M)<1e-6 for a,b in zip(R,S)) for S in itertools.permutations(Zs))
        if not ok: bad.append((kind,nm,x,Zs))
    for it in range(N):
        X=sorted(reals(5)); X=[-x for x in X[::-1]] if sum(x<0 for x in X)>2 else X; Q=sorted(X+[0.]); nm,x=params([b-a for a,b in zip(Q,Q[1:])]); test('A',f"{Q.index(0.)}:{nm}",x,[complex(v) for v in X])
        X=reals(4); y=abs(X.pop()); X=[v for v in X]; q=y*T18*rnd.choice((1,lg(),rnd.random())); Q=sorted([(0.,'0'),(y,'Y')]+[(v,'X') for v in X]); nm,x=params([b[0]-a[0] for a,b in zip(Q,Q[1:])]+[q]); test('B',''.join(t for _,t in Q)+':'+nm,x,[complex(v) for v in X]+[complex(y,q)])
        # D: three rings with arbitrary radii and angles; the normalization of the text is carried out on them
        r=[abs(v)+1e-9 for v in reals(3)]; a=rnd.random()*72; an=[a,a+36*rnd.randrange(2)+rnd.choice((1,-1))*36*rnd.choice((lg(),rnd.random())),rnd.random()*72 if rnd.random()<.5 else a+36*rnd.randrange(2)+36*lg()]
        m=sorted((t%36,i) for i,t in enumerate(an)); gp=[(m[(i+1)%3][0]-m[i][0])%36 for i in range(3)]
        if min(gp)<1e-9 or max(gp)==0: continue
        k=max(range(3),key=lambda i:gp[i]); C,A,B=(m[(k+1+i)%3][1] for i in range(3)); Zs=[r[i]*cmath.exp(1j*PI*an[i]/180) for i in range(3)]
        def sd(i): t=(an[i]-an[A])%72; t=t-72 if t>54 else t; return (1,t) if abs(t)<=18+6.01 and abs(t)<36-abs(t)+12.02 and abs(t)<=24.0001 else (-1,t-36)      # ring i = sign * r e^{i t}, |t|<=24
        (sb,tb),(sc,tc)=sd(B),sd(C)
        if tb<0: sb,tb=-sb,tb+36
        if tc>0: sc,tc=-sc,tc-36
        P={'A':r[A],'B':r[B]*math.cos(PI*tb/180),'C':r[C]*math.cos(PI*tc/180)}; H={'B':r[B]*math.sin(PI*tb/180),'C':-r[C]*math.sin(PI*tc/180)}; W=Zs
        if P['B']>P['C']: P['B'],P['C'],H['B'],H['C'],sb,sc=P['C'],P['B'],H['C'],H['B'],sc,sb; W=[z.conjugate() for z in Zs]
        W=[w/(W[A]/abs(W[A])) for w in W]; o=sorted('ABC',key=lambda q:P[q]); nm,x=params([P[o[0]],P[o[1]]-P[o[0]],P[o[2]]-P[o[1]],H['B'],H['C']])
        test('D',f"{o.index('A')}:{nm}:{'+' if sb>0 else '-'}{'+' if sc>0 else '-'}",x,W)
    for b in bad[:5]: print('  not covered:',b)
    done(not bad,f"{3*N} random configurations, charts used {len(used)} of {len(CH)}, not covered {len(bad)}")
if MODE=='zero':
    A={c.nm:c for c in chartsA()}; B={c.nm:c for c in chartsB(3)}; D={c.nm:c for c in chartsD()}
    def blown():
        for c in A.values():
            if c.nm in BLOWN_A:
                for p in PA: yield from blow(c,p,.02)
        for m,p in pointsB().items(): yield from blow(B[m],p,.06)
        for m,ps in pointsD().items():
            for p in ps: yield from blow(D[m],p,.02)
        yield from chartsM2()
    i0,m0=int(sys.argv[3]),int(sys.argv[4]); al=list(blown()); n,w0,w1=zeros(al[i0::m0]); NAMES=[f'k5 zero {c.nm}: done' for c in al[i0::m0]]
    done(len(al)==290 and n==len(al[i0::m0]),f"{n} of {len(al)} charts with constants; largest 'zero' {w0:.0e}, smallest nonzero coefficient {w1:.1e}")
