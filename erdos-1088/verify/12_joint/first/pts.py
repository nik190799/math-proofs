import pickle, sys, time, math, itertools, collections, numpy as np
from flint import fmpz_mpoly_ctx, Ordering, fmpz_poly, acb, arb, ctx
ctx.prec=260
import mpmath as mp; mp.mp.dps=70
C=fmpz_mpoly_ctx.get(('A','B'),Ordering.lex); A,B=C.gens()
nm,pairs,cp=pickle.load(open('plP.pkl','rb'))
P={s:eval(s.replace('^','**'),{'A':A,'B':B}) for s in set(nm)|{x for p in pairs for x in p}}
DD={s:[(int(e[0]),int(e[1]),int(c)) for e,c in p.to_dict().items()] for s,p in P.items()}
def inr(a,b): return 1e-9<b<a-1e-9 and a<math.pi-1e-9
def specd(a,b): 
    v=[a-2*b,a+2*b-2*math.pi,2*a+b-2*math.pi,a-3*b,a+3*b-2*math.pi,3*a+b-2*math.pi,3*a-b-2*math.pi,a+b-math.pi,a-2*math.pi/3,b-2*math.pi/3]
    return min(map(abs,v))
def croots(cs):
    while len(cs)>1 and abs(cs[-1])<1e-9*max(1e-300,max(map(abs,cs))): cs=cs[:-1]
    return np.roots(cs[::-1]) if len(cs)>1 else np.array([])
def polyB(s,a): # double coeffs in B at A=e^{ia}
    d=DD[s]; n=max(e[1] for e in d); c=[0j]*(n+1)
    for i,j,k in d: c[j]+=k*np.exp(1j*a*i)
    return c
mode=sys.argv[1]
def emit(l,a,b):
    pts=[(mp.mpf(0),mp.mpf(0))]+[(mp.cos(x),mp.sin(x)) for x in (-a,-b,0,b,a)]
    print(l,6,*[mp.nstr(c,36) for p in pts for c in p])
def polish(s,a,b0): # hp root in B of f(A0,B) nearest
    d=DD[s]; n=max(e[1] for e in d); c=[mp.mpc(0)]*(n+1); Aa=mp.expj(a)
    for i,j,k in d: c[j]+=k*Aa**i
    m=max(abs(x) for x in c)
    while len(c)>1 and abs(c[-1])<m*mp.mpf(10)**-40: c.pop()
    if len(c)<2: return None
    try: r=mp.polyroots(c[::-1],maxsteps=200,extraprec=300,error=False)
    except mp.NoConvergence: return None
    z=min(r,key=lambda z:abs(z-mp.expj(b0))); return z
if mode=='curves':
    # samples on every named curve, over a fine a-grid (and a-only curves)
    for t,s in enumerate(nm):
        k=0
        G=np.linspace(.0037,math.pi-.0041,900)
        cand=[]
        if all(e[1]==0 for e in DD[s]):
            for z in np.roots([sum(c for i,j,c in DD[s] if i==u) for u in range(max(e[0] for e in DD[s]),-1,-1)]):
                a=np.angle(z)
                if abs(abs(z)-1)<1e-9 and 0<a<math.pi: 
                    ah=[mp.arg(r) for r in mp.polyroots([sum(c for i,j,c in DD[s] if i==u) for u in range(max(e[0] for e in DD[s]),-1,-1)],maxsteps=200,extraprec=200) if abs(r-z)<1e-6][0]
                    cand+=[(ah,mp.mpf(b)) for b in (a*.1234,a*.3777,a*.61,a*.93)]
        else:
            for a in G:
                for z in croots(polyB(s,a)):
                    if abs(abs(z)-1)<1e-7:
                        b=float(np.angle(z))
                        if inr(a,b) and specd(a,b)>1e-3: cand.append((a,b))
            step=max(1,len(cand)//12); cand=cand[step//2::step]
            o=[]
            for a,b in cand:
                a=mp.mpf(float(a)); z=polish(s,a,b)
                if z is not None and abs(abs(z)-1)<mp.mpf(10)**-25: o.append((a,mp.arg(z)))
            cand=o
        for a,b in cand: emit(f'c{t}',a,b); k+=1
        if not k: print(f'# c{t} no points in range: {s}',file=sys.stderr)
else:
    W=sorted(set(map(tuple,pairs))|set(cp)); i0,i1=int(sys.argv[2]),int(sys.argv[3]); t0=time.time()
    live=set(open('live.txt').read().split('\n')) if mode=='live' else None
    rc={}; seen={}; fails=0
    def cr(f):
        k=str(f)
        if k not in rc:
            o=[]
            for z,_ in f.complex_roots():
                zz=complex(z)
                if abs(abs(zz)-1)<1e-12 and 0<np.angle(zz)<math.pi-1e-12: o.append(z)
            rc[k]=[(mp.arg(mp.mpc(z.real.mid().str(75,radius=False),z.imag.mid().str(75,radius=False)))) for z in o]
        return rc[k]
    for idx,(f,g) in enumerate(W):
        if not i0<=idx<i1: continue
        if live is not None and not (f in live and g in live): continue
        if all(e[1]==0 for e in DD[f]): f,g=g,f
        if all(e[1]==0 for e in DD[f]): continue
        r=P[f].resultant(P[g],'B')
        assert r!=0
        d=r.to_dict(); u=[0]*(max(int(e[0]) for e in d)+1)
        for e,c in d.items(): u[int(e[0])]=c
        for h,_ in fmpz_poly(u).factor()[1]:
            if h.degree()<1: continue
            for a in cr(h):
                af=float(a); cs=polyB(f,af); cg=polyB(g,af)
                for z in croots(cs):
                    if abs(abs(z)-1)>1e-4: continue
                    b=float(np.angle(z))
                    if not (0<b<af+1e-4): continue
                    if abs(sum(c*z**j for j,c in enumerate(cg)))>1e-3*sum(abs(c) for _,_,c in DD[g]): continue
                    zz=polish(f,a,b)
                    if zz is None: fails+=1; continue
                    if abs(abs(zz)-1)>mp.mpf(10)**-18: continue
                    bb=mp.arg(zz); Aa=mp.expj(a)
                    val=abs(sum(c*Aa**i*zz**j for i,j,c in DD[g]))
                    if val>mp.mpf(10)**-14: continue
                    if not inr(af,float(bb)): continue
                    key=(mp.nstr(a,18),mp.nstr(bb,16))
                    if key in seen: continue
                    seen[key]=1; emit(f'p{idx}:{math.degrees(af):.6f},{math.degrees(float(bb)):.6f}:{specd(af,float(bb)):.1e}',a,bb)
        if idx%500==0: print(idx,len(seen),fails,time.time()-t0,file=sys.stderr,flush=True)
    print('done',len(seen),'fails',fails,time.time()-t0,file=sys.stderr)
