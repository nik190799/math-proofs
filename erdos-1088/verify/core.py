# exact decision of one equality pattern over Q.
import subprocess,os,re,time,select,random,resource
from collections import Counter
import flint
from flint import fmpq,fmpq_mat,fmpq_poly,fmpz_poly
flint.ctx.prec=128
SING=os.environ.get('SINGULAR','Singular')
VAR='abcdefghkl'
class Limit(Exception): pass
class SErr(Exception): pass
class Sing:                         # persistent Singular process, killed at a time limit
    def __init__(s): s.p=None
    def start(s):
        def lim(): resource.setrlimit(resource.RLIMIT_AS,(2900000000,2900000000))
        s.p=subprocess.Popen([SING,'-q'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,preexec_fn=lim)
        s.n=0; s.run('LIB "elim.lib"; option(redSB); short=1;',20)
    def kill(s):
        if s.p: s.p.kill(); s.p.wait(); s.p.stdin.close(); s.p.stdout.close(); s.p=None
    def run(s,cmd,limit):
        if s.p is None or (s.n>400 and cmd.startswith('if(defined(r))')):   # restart only before a new pattern
            s.kill(); s.start()
        s.n+=1; end=time.time()+limit; buf=b''
        try: s.p.stdin.write((cmd+'\n"@@END";\n').encode()); s.p.stdin.flush()
        except BrokenPipeError: s.kill(); raise SErr('pipe')
        fd=s.p.stdout.fileno()
        while not buf.endswith(b'@@END\n'):
            r=end-time.time()
            if r<=0 or not select.select([fd],[],[],r)[0]: s.kill(); raise Limit()
            x=os.read(fd,1<<20)
            if not x: s.kill(); raise SErr('died '+buf[-200:].decode())
            buf+=x
        o=buf[:-6].decode()
        if '?' in o or re.search('signal|restart|[Ss]egment|Bus error|halt',o): s.kill(); raise SErr('crash/err '+o[:300])
        return o
def ix(i,j): return j*(j-1)//2+i if i<j else i*(i-1)//2+j
def setup(p,base=None):            # gauge: base edge -> (0,0),(1,0)
    n=next(k for k in(4,5,6,7) if k*(k-1)//2==len(p))
    E=[(i,j) for j in range(n) for i in range(j)]
    if base is None:
        c0=Counter(p).most_common(1)[0][0]; base=next(x for x in E if p[ix(*x)]==c0)
    X={base[0]:('0','0'),base[1]:('1','0')}; v=iter(VAR); c0=p[ix(*base)]
    for i in range(n):
        if i not in X: X[i]=(next(v),next(v))
    D=lambda x:'((%s)-(%s))^2+((%s)-(%s))^2'%(X[x[0]][0],X[x[1]][0],X[x[0]][1],X[x[1]][1])
    rep={c0:'1'}; eq=[]
    for x in E:
        if x==base: continue
        q=p[ix(*x)]
        if q in rep: eq.append(D(x)+'-(%s)'%rep[q])
        else: rep[q]=D(x)
    return n,E,base,X,eq,[rep[q] for q in rep if q!=c0]
def head(n,eq,nz): return 'if(defined(r)){kill r;} ring r=0,(%s),dp; ideal J=%s; ideal NZ=%s;\n'%(','.join(VAR[:2*n-4]),',\n'.join(eq),',\n'.join(nz) or '1')
SAT='if(dim(G)>0){for(j=1;j<=size(NZ);j++){if(reduce(1,G)!=0){G=std(sat_with_exp(G,ideal(NZ[j]))[1]);}}}\n'
OUT='if(reduce(1,G)!=0){"@@C",dim(G),mult(G); H[size(H)+1]=G; if(dim(G)>0){mx=1;}}\n'
def diffs(nz): d=['1']+nz; return ['(%s)-(%s)'%(d[j],d[i]) for i in range(len(d)) for j in range(i+1,len(d))]
def cmd(n,eq,nz,method):
    if method.endswith('x'): nz=nz+diffs(nz); method=method[:-1]   # exact pattern: colours must also differ
    if method=='facp':  # no early exit, print the components of dimension>=1
        return cmd(n,eq,nz,'fac').replace('if(mx==0){','if(1){')+'for(i=1;i<=size(H);i++){if(dim(H[i])>0){"@@G",i,string(interred(H[i]));}}\n'
    o=head(n,eq,nz)+'int i,j,mx; ideal G; list H,L;\n'
    if method=='fac':
        return o+'L=facstd(J,NZ); for(i=1;i<=size(L);i++){if(mx==0){G=std(L[i]); if(reduce(1,G)!=0){\n'+SAT+OUT+'}}} "@@N",size(H);\n'
    if method=='std': # saturation always, also in dimension 0
        return o+'G=std(J);\n'+SAT.replace('if(dim(G)>0)','if(1)')+OUT+'"@@N",size(H);\n'
    if method=='rab': # extra variable t with t*prod=1 (one variable), eliminated by a product order
        return o.replace('dp;','dp;',1)+'G=std(J); for(j=1;j<=size(NZ);j++){if(reduce(1,G)!=0){ring rr=0,(tt,%s),(dp(1),dp); ideal G=imap(r,G); ideal NZ=imap(r,NZ); G=std(G+ideal(tt*NZ[j]-1)); G=nselect(G,1); setring r; G=std(imap(rr,G)); kill rr;}}\n'%','.join(VAR[:2*n-4])+OUT
TERM=re.compile(r'([+-]?)([^+-]+)')
def parse(s,idx):                    # one polynomial in short notation -> list of (basis index,coefficient)
    r=[]
    if s=='0': return r
    for sg,t in TERM.findall(s):
        m=re.match(r'(\d+(?:/\d+)?)?(.*)$',t); c=m.group(1); mon=m.group(2)
        if c is None: c=fmpq(1)
        else:
            u=c.split('/'); c=fmpq(int(u[0]),int(u[1]) if len(u)>1 else 1)
        r.append((idx[mon or '1'],-c if sg=='-' else c))
    return r
def algebra(S,i,N,limit):           # multiplication matrices of Q[x]/H[i]; row j of M_k = NF(x_k*b_j)
    o=S.run('ideal B%d=kbase(H[%d]); "@@B",string(B%d);'%(i,i,i)+''.join('"@@M",string(reduce(var(%d)*B%d,H[%d]));'%(k,i,i) for k in range(1,N+1)),limit).replace('\n','')
    f=o.split('@@'); B=f[1][2:].split(','); m=len(B); idx={b:j for j,b in enumerate(B)}; Ms=[]
    for g in f[2:]:
        v=g[2:].split(',')
        if len(v)==1 and m>1: v=v*1+['0']*(m-1)      # ideals drop nothing in string(), safeguard only
        assert len(v)==m,(len(v),m)
        T=[[fmpq(0)]*m for _ in range(m)]
        for j,s in enumerate(v):
            for a,c in parse(s,idx): T[j][a]=c
        Ms.append(fmpq_mat(T) if m else None)
    assert len(Ms)==N and '1' in idx
    return Ms,idx['1'],m
LF=[(1,2,-1,3,-2,5,4,-3,7,-5),(3,1,5,-2,7,4,-6,11,-9,13),(13,-7,29,17,-5,31,23,-11,37,19),(101,37,-59,83,71,-97,43,67,53,-61),(1009,-733,877,541,-613,389,953,701,-467,809)]
def sqf(f):
    f=f.numer(); g=f.gcd(f.derivative())
    return fmpq_poly(f)/fmpq_poly(g) if g.degree()>0 else fmpq_poly(f)
def polymat(f,M,m):
    c=[f[i] for i in range(f.degree()+1)]; I=fmpq_mat([[int(a==b) for b in range(m)] for a in range(m)]); R=I*c[-1]
    for x in reversed(c[:-1]): R=R*M+I*x
    return R
def rur(Ms,one,m,l):                # -> (mu, coordinate polynomials) if the form l is cyclic, else None
    N=len(Ms); ML=Ms[0]*l[0]
    for k in range(1,N): ML=ML+Ms[k]*l[k]
    v=fmpq_mat([[int(j==one) for j in range(m)]]); e=v; R=[]
    for i in range(m): R+=v.entries(); v=v*ML
    A=fmpq_mat(m,m,R).transpose(); b=[]
    rh=[(e*M).entries() for M in Ms]+[v.entries()]
    try: Y=A.solve(fmpq_mat([[r[i] for r in rh] for i in range(m)]))
    except ZeroDivisionError: return None
    co=[fmpq_poly([Y[i,k] for i in range(m)]) for k in range(N)]
    return fmpq_poly([-Y[i,N] for i in range(m)]+[1]),co
def radical(Ms,one,m):              # Seidenberg: divide by all s_k(x_k), s_k squarefree part of the char. polynomial
    rows=[]
    for M in Ms:
        f=M.charpoly(); s=sqf(f)
        if s.degree()<m: rows+=polymat(s,M,m).tolist()
    if not rows: return Ms,one,m
    R,rk=fmpq_mat([[rows[a][one if b==m-1 else (m-1 if b==one else b)] for b in range(m)] for a in range(len(rows))]).rref()   # '1' last so it is never a pivot
    if rk==0: return Ms,one,m
    perm=[one if b==m-1 else (m-1 if b==one else b) for b in range(m)]; piv={}
    for a in range(rk):
        b=next(b for b in range(m) if R[a,b]!=0); piv[perm[b]]=a
    keep=[b for b in range(m) if b not in piv]; inv={perm[b]:b for b in range(m)}; out=[]
    Pm=fmpq_mat([[ (int(b==c) if b not in piv else -R[piv[b],inv[c]]) for c in keep] for b in range(m)])
    for M in Ms:
        out.append(fmpq_mat([[M[a,b] for b in range(m)] for a in keep])*Pm)
    return out,keep.index(one),len(keep)
def pt(X,co,i): return tuple(fmpq_poly([int(X[i][z])]) if X[i][z] in '01' else co[VAR.index(X[i][z])] for z in(0,1))
def solve_all(Slist,p,n,E,X):       # exact list of the irreducible factors (= Galois classes of solutions)
    out=[];seen=set()
    for li,l in enumerate(LF):
        out=[];seen=set();ok=True
        for (Ms,one,m) in Slist:
            r=rur(Ms,one,m,l)
            if r is None:
                Mr,o2,m2=radical(Ms,one,m); r=rur(Mr,o2,m2,l)
                if r is None: ok=False;break
            mu,co=r
            for q,_ in mu.numer().factor()[1]:
                q=fmpq_poly(q); q=q/q[q.degree()]; c=[z%q for z in co]
                P=[pt(X,c,i) for i in range(n)]; D={}
                for e in E:
                    a,b=P[e[0]],P[e[1]]; u=a[0]-b[0]; w=a[1]-b[1]; D[e]=(u*u+w*w)%q
                cl={}
                for e in E: cl.setdefault(p[ix(*e)],D[e]); assert cl[p[ix(*e)]]==D[e],'equation fails'
                if any(d==0 for d in cl.values()): continue           # merged points (or isotropic)
                key=(str(q),str(c))
                if key in seen: continue
                seen.add(key); extra=len({str(d) for d in cl.values()})<len(cl)
                out.append((q,c,extra))
        if ok: return li,out
    raise SErr('no separating form')
def real(q,c):
    old=flint.ctx.prec
    try:
        z=q.numer()
        while 1:
            rr=[t for t,_ in z.complex_roots() if t.imag==0] if z.degree()>1 else [flint.acb(flint.arb(-z[0])/flint.arb(z[1]))]
            S=[]
            for t in rr:
                t=t.real; S.append([evalp(x,t) for x in c])
            if all(float(x.rad())<1e-25*(1+abs(float(x.mid()))) for s in S for x in s): return S
            flint.ctx.prec*=2
            if flint.ctx.prec>40000: raise SErr('precision')
    finally: flint.ctx.prec=old
def evalp(f,t):
    r=flint.arb(0)
    for i in range(f.degree(),-1,-1): r=r*t+flint.arb(f[i])
    return r
def noreal(g):                       # a generator in one variable without real root -> no real point
    v=set(re.findall('[a-hkl]',g))
    if len(v)!=1 or not g.replace(v.copy().pop(),'').strip('+-/0123456789')=='': return False
    v=v.pop(); c={}
    for sg,t in TERM.findall(g):
        m=re.match(r'(\d+)?(?:'+v+r'(\d*))?$',t); k=0 if v not in t else int(m.group(2) or 1); c[k]=c.get(k,0)+(-1 if sg=='-' else 1)*int(m.group(1) or 1)
    f=fmpz_poly([c.get(i,0) for i in range(max(c)+1)])
    return f.degree()>0 and not any(t.imag.contains(0) for t,_ in f.complex_roots())
def exactp(S,p,n,eq,nz,C,R):         # dimension>=1: repeat with 'different colours differ'. True: C replaced, only dimension 0 left
    R.update(v='P',dim=max(c[0] for c in C),deg=[c[1] for c in C if c[0]>0][0])
    t=time.time()
    try: o=S.run(cmd(n,eq,nz,'facpx'),XLIM)
    except (Limit,SErr) as e: R['xl']=repr(e)[:60]; return False    # stays allowed: sound
    try: K=comps(o)
    except SErr as e: R['xl']=repr(e)[:60]; return False
    f=o.replace('\n','').split('@@')[1:]
    for x in f:
        if x[0]=='G':
            i,g=x[1:].split(None,1)
            if any(noreal(y) for y in g.split(',')): K[int(i)-1]=None; R['nrc']=R.get('nrc',0)+1
    R['xt']=round(time.time()-t,3); d=[k[0] for k in K if k]
    if d and max(d)>0: R.update(dimx=max(d),degx=[k[1] for k in K if k and k[0]>0]); return False
    R['cd']=R.pop('dim'); C[:]=K if d else []; return True
def comps(o):                        # component lines; the end mark must be there once and agree, else the answer is refused
    C=[tuple(map(int,l.split()[1:3])) for l in o.splitlines() if l.startswith('@@C')]
    N=[int(l.split()[1]) for l in o.splitlines() if l.startswith('@@N')]
    if N!=[len(C)]: raise SErr('end mark %s for %d components'%(N,len(C)))
    return C
XLIM=4
def decide(S,p,stages,base=None,rlimit=60):
    """-> dict v: E empty / Z finite / P dimension>=1 / T leftover"""
    t0=time.time(); why=''
    for method,lim,bi in stages:
        n,E,b,X,eq,nz=setup(p,base if bi is None else [(i,j) for j in range({15:6,21:7,10:5}[len(p)]) for i in range(j)][bi%len(p)])
        t1=time.time()
        try:
            C=comps(S.run(cmd(n,eq,nz,method),lim))
            R={'m':method,'b':list(b),'gb':round(time.time()-t1,3)}
            if not C: R['v']='E'
            elif max(c[0] for c in C)>0 and not exactp(S,p,n,eq,nz,C,R): pass
            else:
                if not C: R.update(v='E',t=round(time.time()-t0,3)); return R
                A=[algebra(S,i+1,2*n-4,rlimit) for i in range(len(C)) if C[i]]
                if [a[2] for a in A]!=[c[1] for c in C if c]: raise SErr('size of the basis')   # must be the multiplicity printed with the component
                t2=time.time(); li,F=solve_all(A,p,n,E,X)
                R.update(v='Z' if any(not f[2] for f in F) else 'E',dim=0,deg=sum(c[1] for c in C if c),nc=sum(f[0].degree() for f in F),nx=sum(f[0].degree() for f in F if not f[2]),l=li,F=[])
                for q,c,x in F:
                    s=real(q,c); g={'q':str(q.numer()),'r':len(s),'x':int(x)}
                    if s and not x: g['s']=[[y.str(20,radius=True) for y in z] for z in s]; g['c']=[str(y) for y in c]
                    R['F'].append(g)
                R['nr']=sum(g['r'] for g in R['F']); R['nrx']=sum(g['r'] for g in R['F'] if not g['x']); R['ru']=round(time.time()-t2,3)
            R['t']=round(time.time()-t0,3); return R
        except Limit: why+=method+':limit '
        except (SErr,AssertionError,ValueError,OverflowError) as e: why+=method+':'+repr(e)[:200]+' '
        except MemoryError: why+=method+':mem '
    return {'v':'T','why':why,'t':round(time.time()-t0,3)}
FAST=[('std',.06,None),('fac',.15,None),('std',.5,None),('fac',1,4),('std',2,None),('fac',2,9),('std',15,None),('fac',15,13),('std',30,6)]
