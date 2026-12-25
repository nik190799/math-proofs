# refute(): the exact decision whether a pattern of equal distances is possible in the plane (Groebner bases over Q by Singular, real roots by SymPy).
# As a program: second route for one vector of class sizes about the far point x: SAT with the rules of ktab.py, refute() on demand, hull rule. usage: ceg.py 3221 [maxsec]
# Singular: the program named in the environment variable SINGULAR, or Singular on the PATH. Files are read and written in the current directory.
import sys,time,itertools as I,subprocess,select,os,random,pickle,shutil,numpy as np
from pysat.solvers import Solver
from ktab import rules,lab
import sympy
SB=os.environ.get('SINGULAR') or shutil.which('Singular') or sys.exit('Singular not found: set SINGULAR')
class Sing:
    def __init__(s): s.p=None; s.calls=0; s.t=0
    def start(s):
        s.p=subprocess.Popen([SB,'-q','--no-rc'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=False)
        os.set_blocking(s.p.stdout.fileno(),False)
    def run(s,cmd,to=5):
        t0=time.time(); s.calls+=1
        if s.p is None or s.p.poll() is not None: s.start()
        s.p.stdin.write((cmd+'\nprint("@@END");\n').encode()); s.p.stdin.flush(); b=b''
        while b'@@END' not in b:
            r=select.select([s.p.stdout],[],[],max(0.01,to-(time.time()-t0)))[0]
            if r:
                d=s.p.stdout.read()
                if d==b'': break
                if d: b+=d
            if time.time()-t0>to: s.p.kill(); s.p.wait(); s.p=None; s.t+=time.time()-t0; return None
        s.t+=time.time()-t0; return b.decode()
SG=Sing()
def refute(m,eqs,neq=(),to=4):
    """eqs: list of (edge,edge), edges=(i,j) of points 0..m-1.  True iff NO m distinct real points satisfy all equalities (and inequalities neq).
    Proof: normalise one edge to (0,0)-(1,0); ideal over Q saturated by all squared distances; =1, or zero-dimensional with a coordinate having no real value."""
    deg={}
    for a,b in eqs:
        for e in(a,b): deg[e]=deg.get(e,0)+1
    if not deg: return False
    e0=max(sorted(deg),key=lambda e:deg[e]); o=list(e0)+[p for p in range(m) if p not in e0]
    X={};Y={}; X[o[0]],Y[o[0]]='0','0'; X[o[1]],Y[o[1]]='1','0'
    for i,p in enumerate(o[2:]): X[p],Y[p]=f'x({i+1})',f'y({i+1})'
    k=m-2; D=lambda e:f'((({X[e[0]]})-({X[e[1]]}))^2+(({Y[e[0]]})-({Y[e[1]]}))^2)'
    I0=','.join(D(a)+'-'+D(b) for a,b in eqs)
    # distinct points: one saturation per class of equal edges
    cl={}
    def f(e):
        while cl.get(e,e)!=e: e=cl[e]
        return e
    for a,b in eqs: cl[f(a)]=f(b)
    reps=[e for e in sorted({f(e) for e in I.combinations(range(m),2)}) if f(e)!=f(e0)]
    S=','.join([D(e) for e in reps]+[D(a)+'-'+D(b) for a,b in neq]) or '1'
    cmd=f'''kill_all=0;''' if 0 else ''
    cmd+=f'''if(defined(R)){{kill R;}} ring R=0,(x(1..{k}),y(1..{k})),dp; option(redSB); ideal J={I0}; J=std(J); ideal S={S}; int i; ideal Q; int ch=1;
while(ch and reduce(1,J)!=0){{ ch=0; for(i=1;i<=size(S);i++){{ if(reduce(1,J)==0){{break;}} Q=std(quotient(J,S[i])); if(size(reduce(Q,J))>0){{ch=1;J=std(Q);}} }} }}
print("D="+string(dim(J))); if(dim(J)==0){{ print("V="+string(vdim(J))); ideal U=finduni(J); for(i=1;i<=ncols(U);i++){{print("U="+string(U[i]));}} }} kill i,ch;'''
    r=SG.run(cmd,to)
    if r is None: return None
    if '?' in r: 
        print('SINGULAR ERROR',r[:300],cmd); sys.exit(1)
    d=[int(l[2:]) for l in r.split('\n') if l.startswith('D=')][0]
    if d==-1: return True
    if d==0:
        for l in r.replace('\\\n','').split('\n'):
            if l.startswith('U='):
                q=l[2:].replace('^','**').replace('(','').replace(')',''); P=sympy.Poly(sympy.sympify(q))
                if P.count_roots()==0: return True
    return False
def canon(m,col):
    # canonical form of a colouring of pairs of m points
    best=None
    for p in I.permutations(range(m)):
        mp={};r=[]
        for a,b in I.combinations(range(m),2):
            c=col[p[a]][p[b]]; r.append(mp.setdefault(c,len(mp)))
        r=tuple(r)
        if best is None or r<best: best=r
    return best
def cls(m,r):
    h={}
    for e,c in zip(I.combinations(range(m),2),r): h.setdefault(c,[]).append(e)
    return h
def main():
    random.seed(1)
    vec=tuple(int(c) for c in sys.argv[1]); mx=float(sys.argv[2]) if len(sys.argv)>2 else 600; n=sum(vec); t0=time.time(); LB=lab(vec)
    C,s,E,pid=rules(n,1); S=Solver(name='cadical195' if n<0 else 'glucose4',bootstrap_with=C); nv=max(abs(l) for c in C for l in c)
    for a,b in I.combinations(range(n),2): S.add_clause([s[0,a,b] if LB[a]==LB[b] else -s[0,a,b]])
    N1=n+1; T=nv+1; F=-T; S.add_clause([T]); ed={}
    for i,(a,b) in enumerate(I.combinations(range(N1),2)): ed[a,b]=ed[b,a]=i
    M=len(ed)//2; L=np.zeros((M,M),dtype=np.int64)
    for a,b in I.combinations(range(N1),2):
        for c,d in I.combinations(range(N1),2):
            i,j=ed[a,b],ed[c,d]
            if i==j: L[i,j]=T; continue
            if b==n and d==n: L[i,j]=s[0,a,c]
            elif b==n or d==n: L[i,j]=F
            else: L[i,j]=E(pid[a,b],pid[c,d])
    EM=np.full((N1,N1),-1); 
    for (a,b),i in ed.items(): EM[a,b]=i
    inj={}
    def add(m,eqs,neq=()):
        if m not in inj: inj[m]=np.array(list(I.permutations(range(N1),m)))
        J=inj[m]; cs=[-L[EM[J[:,a[0]],J[:,a[1]]],EM[J[:,b[0]],J[:,b[1]]]] for a,b in eqs]+[L[EM[J[:,a[0]],J[:,a[1]]],EM[J[:,b[0]],J[:,b[1]]]] for a,b in neq]
        A=np.stack(cs,1); A=A[~(A==T).any(1)]; A=np.unique(np.sort(A,1),axis=0)
        for r in A.tolist(): S.add_clause(r)
        return len(A)
    sizes=[5,6,7]; cache={}; lem=[]; rnd=0; hull=0; left=[]; und=0
    CF={}
    for f_ in sys.argv[3:]:
        for l in pickle.load(open(f_,'rb'))[1]:
            if l[0]=='eq': add(l[1],l[2]); lem.append(l)
            elif l[0]=='neq': add(l[1],l[2],l[3]); lem.append(l)

    while S.solve():
        rnd+=1; mod=S.get_model(); val=lambda l:(mod[abs(l)-1]>0)==(l>0)
        # colour matrix
        rep=[-1]*M; 
        for i in range(M):
            for j in range(i+1):
                if val(int(L[i,j])): rep[i]=j; break
        col=[[0]*N1 for _ in range(N1)]
        for (a,b),i in ed.items(): col[a][b]=rep[i]
        # hull rule: three points B with a common centre x, a nonempty A in N with sum |ba|^2 formally equal for all b in B: then x is the centroid of A, in conv N
        done=False; by={}
        for p in range(n): by.setdefault(LB[p],[]).append(p)
        for B in by.values():
            if len(B)<3 or done: continue
            V=[]
            for a in range(n):
                v=np.zeros((2,M),int)
                for t in(1,2):
                    if B[t]!=a: v[t-1,col[B[t]][a]]+=1
                    if B[0]!=a: v[t-1,col[B[0]][a]]-=1
                V.append(v.ravel())
            V=np.array(V)
            for k in range(1,5):
                for A in I.combinations(range(n),k):
                    if not V[list(A)].sum(0).any():
                        # literals: matching of equal colours; use equalities among edges B x A (spanning per colour)
                        h={}
                        for b in B:
                            for a in A:
                                if a!=b: h.setdefault(col[a][b],set()).add(tuple(sorted((a,b))))
                        pts=sorted(set(A)|set(B)); q={p:i for i,p in enumerate(pts)}; q[n]=len(pts); m=len(pts)+1
                        eq=[((q[B[0]],m-1),(q[B[1]],m-1)),((q[B[0]],m-1),(q[B[2]],m-1))]
                        for es in h.values():
                            es=sorted(es); eq+=[(tuple(sorted((q[es[0][0]],q[es[0][1]]))),tuple(sorted((q[e[0]],q[e[1]])))) for e in es[1:]]
                        if m>6: continue_=True
                        # images with x -> x only
                        J=np.array([p+(n,) for p in I.permutations(range(n),m-1)]); A_=np.stack([-L[EM[J[:,a[0]],J[:,a[1]]],EM[J[:,b[0]],J[:,b[1]]]] for a,b in eq],1)
                        A_=A_[~(A_==T).any(1)]; A_=np.unique(np.sort(A_,1),axis=0)
                        for r in A_.tolist(): S.add_clause(r)
                        hull+=1; done=True; lem.append(('hull',m,eq)); break
                if done: break
        if not done:
            nadd=0
            for m in sizes:
                if m==7: L7=list(I.combinations(range(N1),7)); Qs=random.sample(L7,min(40,len(L7)))
                else: Qs=list(I.combinations(range(N1),m)); random.shuffle(Qs)
                # prefer subsets with few colours
                Qs.sort(key=lambda Q:len({col[a][b] for a,b in I.combinations(Q,2)}))
                if m==7: Qs=Qs[:12]
                for Q in Qs:
                    sub=[[col[a][b] for b in Q] for a in Q]; key=tuple(sub[a][b] for a,b in I.combinations(range(m),2)); d={}; key=tuple(d.setdefault(c,len(d)) for c in key)
                    nc=len(d)
                    if nc>{5:4,6:7,7:9}[m]: continue
                    if m<=5:
                        ck=CF.get(key) 
                        if ck is None: ck=CF[key]=canon(m,sub)
                    else: ck=key
                    if ck in cache: 
                        if cache[ck]: continue_=1
                        continue
                    h=cls(m,ck); eqs=[(es[0],e) for es in h.values() for e in es[1:]]; r=refute(m,eqs); 
                    if r is None: und+=1
                    cache[ck]=r
                    if r:
                        i=0
                        while i<len(eqs):   # minimise
                            t=eqs[:i]+eqs[i+1:]
                            if t and refute(m,t,to=1): eqs=t
                            else: i+=1
                        lem.append(('eq',m,eqs)); add(m,eqs); nadd+=1
                        if nadd>=3 or m>=6: break
                    elif r is False and m==5:   # try with "colours are different"
                        rp=[es[0] for es in h.values()]; neq=list(I.combinations(rp,2))
                        if len(rp)<=4 and refute(m,eqs,neq):
                            j=0
                            while j<len(neq):
                                t=neq[:j]+neq[j+1:]
                                if refute(m,eqs,t,to=1): neq=t
                                else: j+=1
                            lem.append(('neq',m,eqs,neq)); add(m,eqs,neq); nadd+=1; cache[ck]=True
                            if nadd>=3: break
                if nadd: break
            if not nadd:
                h=cls(N1,tuple(col[a][b] for a,b in I.combinations(range(N1),2))); eqs=[(es[0],e) for es in h.values() for e in es[1:]]; r=refute(N1,eqs,to=20)
                left.append((r,[ ''.join(map(str,[])) , [col[a][b] for a,b in I.combinations(range(N1),2)]])); print('FULL',r,len(h),'colours',flush=True)
                if r: lem.append(('full',N1,eqs))
                # block all images under class symmetry is skipped: block this model by its equalities
                cl_=[]
                for es in h.values():
                    for e in es[1:]:
                        l=int(L[ed[es[0]],ed[e]]); 
                        if l!=T: cl_.append(-l)
                if not r:
                    rp=[es[0] for es in h.values()]; cl_+=[int(L[ed[a],ed[b]]) for a,b in I.combinations(rp,2) if abs(int(L[ed[a],ed[b]]))!=T]
                S.add_clause(cl_)
        if rnd%10==0 or rnd<5: print(f'round {rnd} lemmas {len(lem)} (hull {hull}) und {und} sing {SG.calls} {SG.t:.0f}s total {time.time()-t0:.0f}s left {len(left)} last {lem[-1][:2] if lem else 0}',flush=True); pickle.dump((vec,lem,left),open(f'lem{sys.argv[1]}.pkl','wb'))
        if time.time()-t0>mx: print('TIMEOUT'); break
    else: print('*** UNSAT: no survivor' if all(r for r,_ in left) else '*** finished, not refuted: %d'%sum(1 for r,_ in left if not r))
    pickle.dump((vec,lem,left),open(f'lem{sys.argv[1]}.pkl','wb')); print(vec,'rounds',rnd,'lemmas',len(lem),'hull',hull,'sing calls',SG.calls,f'{SG.t:.0f}s','total',f'{time.time()-t0:.0f}s',flush=True)
    if time.time()-t0>mx or not all(r for r,_ in left): sys.exit(1)
if __name__=='__main__': main()
