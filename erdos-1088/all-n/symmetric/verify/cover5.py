# Cover and factor test for k = 5.  The charts are read from k5.py; the inverse maps and the honesty test ("the rings are different, not 0, and in the classes required") are separate code.
# usage: cover5.py k5.py N      exit code 0 only if nothing is uncovered
# 1 random rings (log-uniform gaps) brought to normal form by separate code -> must lie in a chart of A, B, D
# 2 points of a hole (blown-up point P, tube M2) -> must lie in one of the blow-up charts that k5.py runs, same rings, constraints >= 0
# 3 every factor f of every chart: where f = 0 (solved for one letter) the configuration must be dishonest
import sys,math,random,cmath,collections,re,itertools
src,N=sys.argv[1],int(sys.argv[2]); code=open(src).read(); code=code[:code.index("if MODE=='A':")]; sys.argv=['k5.py','-','cover']; G={}; exec(code,G)
import os; os.remove(G['LF'])
rnd=random.Random(77); pi=math.pi; L='abcdef'; ev={}
def E(q,x):
    if q not in ev: ev[q]=compile(q,q,'eval')
    return eval(ev[q],{'__builtins__':{}},dict(zip(L,x)))
lg=lambda lo=1e-8:10**(math.log10(lo)*rnd.random()); w5=[cmath.exp(2j*pi*i/5) for i in range(5)]
def rings(c,x): return [complex(E(p,x),E(q,x)) for p,q in c.r]
def honest(kind,R):       # relative size of the smallest thing that must not vanish
    m=max(map(abs,R)); h=min(map(abs,R))/m
    if h<1e-13: return h
    if kind=='D': return min([h]+[abs(math.sin(5*cmath.phase(a/b))) for a,b in itertools.combinations(R,2)])
    X=R if kind=='A' else R[1:]
    h=min([h]+[abs(a-b)/m for a,b in itertools.combinations(X,2)])
    return h if kind=='A' else min(h,abs(math.sin(5*cmath.phase(R[0]))))
def same(R,S,tol=1e-7):   # equal up to similarity, order of rings kept or not
    a=max(map(abs,R));b=max(map(abs,S)); R=[z/a for z in R]; S=[z/b for z in S]; sp=sorted(S,key=abs)
    for s in S:
        if abs(abs(s)-abs(R[0]))>tol: continue
        q=R[0]/s
        if all(min(abs(r-t*q*u) for t in S for u in w5)<tol for r in R) and all(min(abs(r-t*q*u) for r in R for u in w5)<tol for t in S): return True
    return False
CH={k:{c.nm:c for c in f} for k,f in (('A',G['chartsA']()),('B',G['chartsB'](3)),('D',G['chartsD']()))}
bad=collections.Counter(); ex={}; used=set()
def fail(k,*a): bad[k]+=1; ex.setdefault(k,a)
def inside(c,x): return len(x)==len(c.v) and all(l-1e-9<=v<=h+1e-9 for v,(l,h) in zip(x,c.v)) and all(E(q,x)>=-1e-9 for q in c.c)
def sort_(s): o=sorted(range(len(s)),key=lambda i:-s[i]); q=[s[i] for i in o]; return ''.join(map(str,o)),[q[i+1]/q[i] for i in range(len(q)-1)]
def put(kind,nm,x,R):
    c=CH[kind].get(nm); used.add((kind,nm))
    if c is None or not inside(c,x) or not same(rings(c,x),R,1e-6): fail('1 normal form '+kind,nm,x,R)
def gapsort(n): g=[lg() if rnd.random()<.7 else rnd.random() for _ in range(n)]; return g
# ---- 1
for it in range(N):
    g=gapsort(5); z=rnd.randrange(3); p=[0]; [p.append(p[-1]+v) for v in g]; X=[v-p[z] for i,v in enumerate(p) if i!=z]; 
    R=[complex(v) for v in X]; f=rnd.choice((1,-1))     # blind normal form
    Y=sorted(f*v for v in X); Y=Y if sum(v<0 for v in Y)<=2 else sorted(-v for v in Y); k=sum(v<0 for v in Y); q=Y[:k]+[0.]+Y[k:]; nm,x=sort_([b-a for a,b in zip(q,q[1:])])
    put('A',f"{k}:{nm}",x,R)
    # B
    X=[0.]
    while len(X)<4: v=rnd.choice(X)+rnd.choice((1,-1))*lg(); X+=[v] if min(abs(v-u) for u in X)>1e-10 else []
    X=X[1:]; y=rnd.choice(X+[0.])+rnd.choice((1,-1))*lg(); y=y or 1.; t=pi/10*rnd.choice((1,lg(),rnd.random())); Y=abs(y)*cmath.exp(1j*(t*rnd.choice((1,-1))+pi/5*rnd.randrange(10))); R=[Y]+X
    a=cmath.phase(Y); j=round(a/(pi/5)); b=a-j*pi/5; s=(-1)**j; X2=[v*s for v in X]; y2=abs(Y)*math.cos(b); h=abs(Y)*abs(math.sin(b)); q=sorted([(v,'X') for v in X2]+[(0.,'0'),(y2,'Y')]); nm,x=sort_([u[0]-v[0] for v,u in zip(q,q[1:])]+[h])
    if min(x)>1e-14: put('B',''.join(u[1] for u in q)+':'+nm,x,[complex(v).conjugate() if b<0 else complex(v) for v in R])
    # D: gaps of projections and heights given directly through the radii and angles
    r=[1.,0,0]; r[1]=r[0]*rnd.choice((lg(),1+lg(),1-lg()*.99)); r[2]=rnd.choice(r[:2])*rnd.choice((lg(),1+lg(),1-lg()*.99)); rnd.shuffle(r)
    a=[rnd.random()*36]; a+=[a[0]+rnd.choice((36*lg(),-36*lg(),36*rnd.random()))]; a+=[rnd.choice(a)+rnd.choice((36*lg(),-36*lg(),36*rnd.random()))]; R=[u*cmath.exp(1j*pi/180*(v+36*rnd.randrange(10))) for u,v in zip(r,a)]
    if honest('D',R)<1e-9: continue
    ok=False                                             # try every choice of the axis ring and both reflections; take the one that satisfies the text
    an=[math.degrees(cmath.phase(z)) for z in R]; cand=[]
    for i in range(3):
        o=[j for j in range(3) if j!=i]; d=[(an[j]-an[i])%36 for j in o]
        if d[0]<d[1]: o=o[::-1]; d=d[::-1]               # o[0] has the larger residue, so o[0] is at -(36-d0), o[1] at +d1
        cand.append((d[1]+36-d[0],i,o[1],o[0],d[1],36-d[0]))
    s,i,B,C,tb,tc=min(cand); tb*=pi/180; tc*=pi/180; sg=lambda j,t:1 if round((math.radians(an[j]-an[i])-t)/(pi/5))%2==0 else -1
    sb,sc=sg(B,tb),sg(C,-tc); pb,hb,pc,hc=abs(R[B])*math.cos(tb),abs(R[B])*math.sin(tb),abs(R[C])*math.cos(tc),abs(R[C])*math.sin(tc)
    if pb>pc: pb,hb,sb,pc,hc,sc=pc,hc,sc,pb,hb,sb; R=[z.conjugate() for z in R]
    pr=sorted([(pb,1,'B'),(pc,2,'C'),(abs(R[i]),0,'A')]); nm,x=sort_([pr[0][0],pr[1][0]-pr[0][0],pr[2][0]-pr[1][0],hb,hc])
    put('D',f"{[q[2] for q in pr].index('A')}:{nm}:{'+' if sb>0 else '-'}{'+' if sc>0 else '-'}",x,R)
print("1: charts met",{k:f"{sum(u[0]==k for u in used)}/{len(CH[k])}" for k in CH},dict(bad)); sys.stdout.flush()
# ---- 2 blown-up points
def dupl(): # (kind, chart, P, d)
    for c in CH['A'].values():
        for P in G['PA']: yield 'A',c,P,.02
    for m,P in G['pointsB']().items(): yield 'B',CH['B'][m],P,.06
    for m,Q in G['pointsD']().items():
        for P in Q: yield 'D',CH['D'][m],P,.02
allch=[(k,c) for k in CH for c in CH[k].values()]; nb=0; hit=collections.Counter(); tot=collections.Counter()
for kind,c,P,d in dupl():
    B=G['blow'](c,P,d); allch+=[(kind,b) for b in B]; byn={b.nm.split('/')[1]:b for b in B}
    for _ in range(max(20,N//200)):
        v=[]
        for j in range(4):
            p=P[j][1]; lo,hi=max(c.v[j][0],p-d),min(c.v[j][1],p+d); e=d*lg(1e-6); q=p+rnd.choice((1,-1))*e; q=p-(q-p) if not lo<=q<=hi else q; v.append(q)
        if not all(E(q,v)>=0 for q in c.c): continue
        R=rings(c,v)
        if honest(kind,R)<1e-7: continue
        tot[kind]+=1; dv=[v[j]-P[j][1] for j in range(4)]; i=max(range(4),key=lambda j:abs(dv[j])); s=abs(dv[i]); b=byn.get(L[i]+('+' if dv[i]>0 else '-')); 
        if b is None: fail('2 no blow-up chart',c.nm,v); continue
        x=[s if j==i else dv[j]/s for j in range(4)]; hit[b.nm]+=1
        if not inside(b,x): fail('2 outside the blow-up chart',c.nm,b.nm,x)
        elif not same(rings(b,x),R): fail('2 other rings',c.nm,b.nm,x)
        elif min([abs(E(f,x)) for f in b.f])<1e-13: fail('2 factor 0',b.nm,x)
print("2: points tested",dict(tot),"blow-up charts met",len(hit),dict(bad))
# ---- 2b tube M2
M2=list(G['chartsM2']()); allch+=[('D',b) for b in M2]; n2=0; hm=collections.Counter(); tub=[c for c in CH['D'].values() if c.nm.split(':')[1][0]=='1']
while n2<N:
    c=rnd.choice(tub); x=[rnd.choice((rnd.random(),lg(1e-5),1-lg(1e-5))) for _ in range(4)]
    R=rings(c,x); 
    if not all(E(q,x)>=0 for q in c.c) or honest('D',R)<1e-8: continue
    if not all(abs(E(p,x))<=q[1] for q in c.H[:1] for p in q[0]): continue
    n2+=1; S=sorted(R,key=abs); T,A,B=S; h=abs(B)/abs(A)-1; t=math.degrees(cmath.phase(B/A))%36; rf=t>18; 
    if rf: T,A,B=[z.conjugate() for z in (T,A,B)]; t=36-t
    m='' if round((math.degrees(cmath.phase(B/A))-t)/36)%2==0 else '-'; a=math.degrees(cmath.phase(T/A)); a=(a+36)%72-36; u=math.tan(math.radians(t)/2); v=math.tan(math.radians(a)/2); e=abs(T)/abs(A)/(1+v*v); ok=False
    for b in M2:
        if b.nm.startswith('M20'):
            if m: continue
            q=dict(e=e,h=h,u=u); z=[q[k] for k in b.nm[3:]]
            if z[0]==0 or z[1]==0: continue
            y=[z[0],z[1]/z[0],z[2]/z[1],v]
        else:
            if b.nm.split('/')[0]!='M2'+m: continue
            y=[e,h/e,u,v] if b.nm.endswith('a+') else ([e/h,h,u,v] if h>0 else None)
        if y and inside(b,y) and same(rings(b,y),[T,A,B]) and min(abs(E(f,y)) for f in b.f)>1e-14: ok=True; hm[b.nm]+=1
    if not ok: fail('2b tube not covered',c.nm,x,(e,h,u,v,m))
print("2b: tube points",n2,dict(hm),dict(bad))
# ---- 3 factors
nf=0
for kind,c in allch:
    for f in c.f:
        for _ in range(4):
            x=[l+(h-l)*rnd.random() for l,h in c.v]; l=rnd.choice(sorted(set(re.findall('[a-f]',f)))); i=L.index(l); x[i]=0.; f0=E(f,x); x[i]=1.; f1=E(f,x)
            if f1==f0: continue
            x[i]=f0/(f0-f1)
            if not c.v[i][0]-1e-12<=x[i]<=c.v[i][1]+1e-12: continue
            if not all(E(q,x)>=-1e-12 for q in c.c): continue      # outside the chart
            nf+=1; R=rings(c,x)
            if max(map(abs,R))>0 and honest(kind,R)>1e-9: fail('3 honest zero of a factor',c.nm,f,x,R)
print("3: charts",len(allch),"zeros of factors tested",nf,dict(bad))
for k in ex: print("   ",k,ex[k])
print("COVER TEST",'PASSED' if not bad else 'FAILED'); sys.exit(bool(bad))
