# sizes_third.py: the possible sizes of Claim C17, third program (one edge at a time, labelled counts): compared with cross.py for all cases that occur in the cover (equal), and with three planted errors
# in cross.py (not equal).  sizes_third.py positions SEED ROUNDS: random positions of the two edges; those with possible sizes must be of kind (A) or (B).
import itertools as I, functools, numpy as np, sys
T=((8,3,2,2),(8,3,1,3),(8,2,2,3),(7,3,2,3),(6,3,2,4))
rho=1/46; dl=.0217
bad54=lambda p,q:{p,q}>={5} and min(p,q)>=4
@functools.lru_cache(None)
def split(row,t,cM,cE,cF3,cF4,cm,ce,dM,dE,dF3,dF4,dm,de):
    """(|X_c|,|X_d|) inside M,E,F of ab, t extras of ab lie in X_a or X_b."""
    s,m,e,f=row; R=set()
    for mc in range(m+1):
     for md in range(m+1-mc):
      if (mc and not cM) or (md and not dM): continue
      for ec in range(e-t+1):
       for ed in range(e-t-ec+1):
        if (ec and not cE) or (ed and not dE): continue
        for kind in ('cl','star'):
         if kind=='star' and f==4: continue
         q=f-1 if kind=='star' else f
         for pc,pd in ((0,0),(1,0),(0,1)) if kind=='star' else ((0,0),):
          for gc in range(q+1):
           for gd in range(q+1-gc):
            if gc and gd: continue          # |q_i q_j|<=dl, |cd|=1
            if (pc and gc) or (pd and gd): continue
            if kind=='cl':
                okc={2:True,3:cF3,4:cF4}[f]; okd={2:True,3:dF3,4:dF4}[f]
                if (gc and not okc) or (gd and not okd): continue
            C=mc+ec+pc+gc; D=md+ed+pd+gd
            if not(1<=C<=5 and 1<=D<=5): continue
            if gc and C-gc+q>5: continue
            if gd and D-gd+q>5: continue
            if not((mc and cm)or(ec and ce)or pc or gc): continue
            if not((md and dm)or(ed and de)or pd or gd): continue
            if bad54(C,D): continue
            R.add((C,D))
    return frozenset(R)
def cap(k): return 5 if k>=9 else 6 if k>=7 else 7
@functools.lru_cache(None)
def feas(ka,kb,kc,kd,far,th,tt):
    o=set()
    for r in T:
     for t in range(r[2]+1):
      if r[0]+t>8: continue
      cd=split(r,t,*kc,*kd)
      for r2 in T:
       for t2 in range(r2[2]+1):
        if r2[0]+t2>8: continue
        ab=split(r2,t2,*ka,*kb)
        for c,d in cd:
         if c+d!=r2[0]+t2: continue
         for a,b in ab:
          if a+b!=r[0]+t or a+b+c+d>15: continue
          ok=1
          for i,(p,q,k) in enumerate(((a,c,b+d),(a,d,b+c),(b,c,a+d),(b,d,a+c))):
            if far[i] and bad54(p,q) or th[i] and p+q>cap(k) or tt[i] and p+q>5: ok=0
          if ok:o.add((a,b,c,d))
    return frozenset(o)
def kbits(p,q,w=0.):   # w: relaxation for a neighbourhood
    return (abs(p-q)<=2*rho+w, max(p,q)>=1-rho-w, max(p,q)>=1-3*rho-dl-w, min(p,q)>=1-3*rho-2*dl-w, abs(p-q)<=w, max(p,q)>=1-w)
def positions(seed,N):
    rng=np.random.default_rng(seed); W=1e-3
    s=(5**.5-1)/2; nA=nB=nbad=0; mx=0; mn=9; pd=0; V=set(); ex=[]
    # relaxed by W each sampled point stands for a neighbourhood
    lab=None
    for it in range(N):
        x=rng.random(200000); y=rng.random(200000); a=rng.random(200000)*np.pi
        if it%2: x=rng.random(200000)*.16; y=rng.random(200000)*.16
        X=x+np.cos(a); Y=y-np.sin(a)
        ac=np.hypot(x,y); bc=np.hypot(x-1,y); ad=np.hypot(X,Y); bd=np.hypot(X-1,Y)
        k=(ac<=1+W)&(bc<=1+W)&(ad<=1+W)&(bd<=1+W)
        cr=(x*(-Y)+X*y); k&=(cr>=-W)&(cr<=y-Y+W)
        # quick filter: c must be in M,E or F with allowed... leave to feas
        k&=np.minimum.reduce([ac,bc,ad,bd])>2*rho
        for i in np.nonzero(k)[0]:
            A,B,C,D=ac[i],bc[i],ad[i],bd[i]    # |ac|,|bc|,|ad|,|bd|
            dd=(A,C,B,D)                       # ac, ad, bc, bd
            F=feas(kbits(A,C,W),kbits(B,D,W),kbits(A,B,W),kbits(C,D,W),tuple(z>=.1423+W for z in dd),tuple(z<=.45-W for z in dd),tuple(z<=.06-W for z in dd))
            if not F: continue
            j=int(np.argmin(dd)); oth=[z for t,z in enumerate(dd) if t!=j]
            if dd[j]<=.4:
                nA+=1; mx=max(mx,dd[j]); mn=min(mn,min(oth))
                for (p,q,r,t) in F:            # rename so that the short distance is |ac|
                    v={0:(p,q,r,t),1:(p,q,t,r),2:(q,p,r,t),3:(q,p,t,r)}[j]; V.add(v)
            else:
                nB+=1
                if min(min(v) for v in F)<3: nbad+=1
                # pentagon: |ab|=|cd|=1, one of the four is a side? distance vector compared: three diagonals... record
                pd=max(pd,min(max(abs(dd[t]-(1 if t==u else s)) for t in range(4)) for u in range(4)))
    ok=lambda v:any(all(p<=q for p,q in zip(w,v)) for w in ((2,4,2,4),(2,5,3,3),(3,3,2,5),(3,4,3,4)))
    print('kind A',nA,'max short',mx,'min others',mn,'vectors not covered',[v for v in V if not ok(v)]); print('kind B',nB,'with a size<3:',nbad,'dist to (side x3, diag):',pd)
import cross
def compare(cr,label,lev=4):
    cr.MODES=((0,1),(0,1)); keys=set(); o=cr.feas
    def spy(*k): keys.add(k); return o(*k)
    cr.feas=spy; cr.cover(lev); cr.feas=o
    b=lambda f:tuple(bool(f>>i&1) for i in range(6))
    st=[0,0,0]; exm=None
    for fa,fb,fc,fd,ap,th in keys:
        A=feas(b(fa),b(fb),b(fc),b(fd),tuple(bool(ap>>i&1) for i in range(4)),tuple(bool(th>>i&1) for i in range(4)),tuple(bool(th>>(i+4)&1) for i in range(4)))
        B=o(fa,fb,fc,fd,ap,th); st[0]+= A==B; st[1]+= not A<=B; st[2]+= not B<=A
        if A-B and exm is None: exm=sorted(A-B)[:2]
    print(label,'keys',len(keys),'equal',st[0],'cross too strong',st[1],'cross weaker',st[2],exm,flush=True); return st[1]==0==st[2]
if __name__=='__main__':
    if sys.argv[1:2]==['positions']: positions(int(sys.argv[2]),int(sys.argv[3])); sys.exit()
    ok=compare(cross,'cross.py',5)
    src=open(cross.__file__).read()
    for lab,a,b in (('plant1: row (6,3,2,4) dropped',',(6,3,2,4)]',']'),('plant2: M flag needs equality','(mc and fl&16)','(mc and fl&32)'),('plant3: n<=4','1<=n<=5','1<=n<=4')):
        assert a in src; m=type(sys)('m'); exec(compile(src.replace(a,b),'m','exec'),m.__dict__); ok&=not compare(m,lab)

    print('RESULT','as expected' if ok else 'NOT AS EXPECTED'); sys.exit(not ok)
