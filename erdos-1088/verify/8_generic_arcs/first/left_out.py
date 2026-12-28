# Boxes that the certificate leaves to other charts in (sym).  usage: left_out.py WORKDIR
# A copy of certificate.cpp is made in WORKDIR in which no box is ever closed, so that every box that the functions strip_curves, strip_spots and strip leave out is printed, down to the size
# RWX (default .002) times the chart. For each of them it is checked in rational arithmetic, with pi in [PL,PH], that it lies in the image of the charts named (all inequalities are reduced to
# corners of the box: the functions are multilinear or convex; otherwise the box is divided, at most DEP times).
# Environment: ONLY=charts, GONE=charts taken away (a test: boxes must then be found uncovered). Without WORKDIR in a call from ledger.py only the function check is used.
import sys,json,os,subprocess,collections
from fractions import Fraction as F
from itertools import product
RW=os.environ.get('RWX','.002')
J=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'charts.json'))); PL,PH=F(314159265358979,10**14),F(314159265358980,10**14); PIS=(PL,PH)
UNUSED={85,96,99,109,113,114,115,116,117,118}; GONE=set(int(x) for x in os.environ.get('GONE','').split(',') if x)
used=[k for k in range(len(J)) if J[k][1]==0 and k not in UNUSED]
f=lambda v:F(str(v)); Rg=lambda k:([f(v) for v in J[k][4]],[f(v) for v in J[k][5]])
def has(ks): return not any(k in GONE for k in ks)
q=lambda x:F(x) if isinstance(x,str) else f(x)
umin=lambda ks:min(Rg(k)[0][1] for k in ks); tmax=lambda ks:min(Rg(k)[1][1] for k in ks); tmin=lambda ks:max(Rg(k)[1][0] for k in ks)
def le0(g,b,dep=0):   # g(corner)->upper bound valid if g is convex in each variable
    return all(g(*c)<=0 for c in product(*b))
def curve(b,c,ks_near,ks_far,where,used_=None):
    """box b in terms of (L,t): |L-c(t)|<=m*t (or m*(1-t)), T-range"""
    L0,L1,t0,t1=b
    for ks in (ks_near,ks_far):
        if not has(ks): continue
        m=umin(ks)**2; d0,d1=(t0,t1) if where==0 else (1-t1,1-t0)
        if d0<=0 or not(tmin(ks)**2<=d0 and d1<=tmax(ks)**2): continue
        ok=True
        for p in PIS:
            C=2*p/3
            if c==1:  # L(1-t)-C, rhs m t(1-t) concave
                ok&=all(s*(L*(1-t)-C)-m*t*(1-t)<=0 for s in(1,-1) for L in(L0,L1) for t in(t0,t1))
            elif where==1: # L(1+t)-C, rhs m(1-t^2) concave
                ok&=all(s*(L*(1+t)-C)-m*(1-t*t)<=0 for s in(1,-1) for L in(L0,L1) for t in(t0,t1))
            else:  # rhs m(t+t^2) convex: use the tangent at the middle
                tm=(t0+t1)/2; ok&=all(s*(L*(1+t)-C)-m*(t+2*tm*t-tm*tm)<=0 for s in(1,-1) for L in(L0,L1) for t in(t0,t1))
        if ok: used_ is not None and used_.update(ks); return True
    return False
U4={1:(125,126,127,128),2:(129,130,131,132)}; SQ={1:(77,78,79,80),2:(88,89,90,91)}; L0F={1:F(5,6),2:F(1,2)}; T0={1:F(1,5),2:F(1,3)}
def cone(b,c,U):      # (L,t) box; multilinear in L,t for fixed pi
    ks=U4[c]
    if not has(ks): return False
    X=umin(ks)**2; Tm=tmax(ks); L0,L1,t0,t1=b
    for sx in (1,-1):
        if all(0<sx*(L-L0F[c]*p)<=X and s*(L*((1-t) if c==1 else (1+t))/2-p/3)<=Tm*sx*(L-L0F[c]*p) for p in PIS for L in(L0,L1) for t in(t0,t1) for s in(1,-1)): U.update(ks); return True
    return False
def square(b,c,U):
    if not has(SQ[c]): return False
    ok=all(abs(L-L0F[c]*p)<=F(1,1000) for p in PIS for L in b[:2]) and all(abs(t-T0[c])<=F(1,1000) for t in b[2:])
    if ok:U.update(SQ[c])
    return ok
def corner(b,U):      # -> 11
    if not has((11,)): return False
    (u0,u1),(v0,v1)=Rg(11); m=min(-u0,u1); L0,L1,t0,t1=b
    ok=v0==0 and t0>0 and t1<=v1**2 and all(s*(L-2*p/3)<=m*t0 for s in(1,-1) for p in PIS for L in(L0,L1)); U.update((11,) if ok else ()); return ok
def c112(b,U):
    if not has((112,)): return False
    (u0,u1),(v0,v1)=Rg(112); m=min(-u0,u1); L0,L1,t0,t1=b; d0,d1=1-t1,1-t0
    ok=v0==0 and d0>0 and d1<=v1**2 and all(s*(L-p/3)<=m*d0 for s in(1,-1) for p in PIS for L in(L0,L1)); U.update((112,) if ok else ()); return ok
def Lt(b,U): return curve(b,1,(103,104),(121,122),0,U) or curve(b,2,(105,106),(119,120),0,U) or curve(b,2,(107,108),(123,124),1,U) or any(cone(b,c,U) or square(b,c,U) for c in(1,2)) or corner(b,U) or c112(b,U)
def check(k,b,U,dep=0):
    n,_,te,sg,_,_,_,e=J[k]; te=q(te); u0,u1,v0,v1=b; EP=e.get('EP'); LA=e.get('LA',0); LS=e.get('LS',1)
    r=None
    if e['CH']==7: r=Lt((u0,u1)+tuple(sorted((te+sg*v0,te+sg*v1))),U)
    elif k==6:    # x=U^2, r=a/x=pi T/2-1/3-xT/2; 133,134: x<=X, |a|<=B x^2; otherwise U=|r|, T=x/|r|<1/B in 110,111
        if not has((133,134,110,111)): r=False
        else:
            rm=max(abs(p*T/2-F(1,3)-x*T/2) for p in PIS for T in(v0,v1) for x in(u0*u0,u1*u1)); B=tmax((133,134))
            r=u1*u1<=umin((133,134)) and rm<=umin((110,111)) and tmax((110,111))>=1/B
            # used only if a point of the box is there: 133/134 if some |r|<=B x, 110/111 if some |r|>B x
            if r: U.update((133,134,110,111))
    elif k in(11,112):
        ks=[(1,2,(103,104)),(2,2,(105,106)),(1,2,(121,122)),(2,2,(119,120))] if k==11 else [(3,2,(107,108)),(3,2,(123,124))]; r=False
        for c,_,ks_ in ks:
            if not has(ks_) or not(tmin(ks_)<=v0 and v1<=tmax(ks_)): continue
            g=(lambda p,d:2*p/3/(1-d)) if c==1 else (lambda p,d:-2*p/3/(1+d)) if c==2 else (lambda p,d:p/6/(1-d/2)); m=umin(ks_)**2
            if all(abs(u-g(p,v*v))<=m for u in(u0,u1) for p in PIS for v in(v0,v1)): r=True; U.update(ks_); break
    elif k==16:   # x/d=u, d=T^2; v=u-pi/4: |v|<=A d -> 135; else 136/137 with U=|v|, T=d/|v|<1/A
        r=False
        if has((135,136,137)):
            vm=max(abs(u-p/4) for u in(u0,u1) for p in PIS); A=min(-Rg(135)[0][0],Rg(135)[0][1]); r=v1*v1<=Rg(135)[1][1] and vm<=umin((136,137)) and tmax((136,137))>=1/A; U.update((135,136,137) if r else ())
    elif EP=='1,0,1,1' and LA==0 and te in(F(1,5),F(1,3)):  # x=LS U, d=sg U T, a/x multilinear
        c=1 if te==F(1,5) else 2; m=max(abs(F(2,5)-5*p/12*(LS*sg*T)-sg*u*T/2) if c==1 else abs(F(2,3)+p/4*(LS*sg*T)+sg*u*T/2) for p in PIS for u in(u0,u1) for T in(v0,v1))
        r=has(U4[c]) and m<=tmax(U4[c]) and u1<=umin(U4[c])**2; U.update(U4[c] if r else ())
    elif LA==2 and te==0:   # t=T^2, L=(2pi/3)/(1-t)+LS U^2 t
        t0,t1,w0,w1=v0*v0,v1*v1,u0*u0,u1*u1; r=False
        g=lambda p,t,w:2*p/3/(1-t)+LS*w*t; Ls=[g(PL,t0,w0 if LS>0 else w1) if LS>0 else 2*PL/3/(1-t0)-w1*t1, 2*PH/3/(1-t1)+(w1*t1 if LS>0 else -w0*t0)]
        h=lambda t:t*(1-t)/2; amax=w1*max(h(t0),h(t1),F(1,8) if t0<=F(1,2)<=t1 else 0)
        x0,x1=Ls[0]-5*PH/6,Ls[1]-5*PL/6
        if has(U4[1]) and x0*x1>0 and max(abs(x0),abs(x1))<=umin(U4[1])**2 and amax<=tmax(U4[1])*min(abs(x0),abs(x1)): r=True; U.update(U4[1])
        if not r: r=square((Ls[0],Ls[1],t0,t1),1,U) or square((Ls[0],Ls[1],t0,t1),2,U) or cone((Ls[0],Ls[1],t0,t1),2,U)
    else: raise Exception('chart %d not expected'%k)
    if r: return True
    if dep>=int(os.environ.get('DEP','10')): return False
    um,vm=(u0+u1)/2,(v0+v1)/2
    return all(check(k,s,U,dep+1) for s in (((u0,um,v0,v1),(um,u1,v0,v1)) if dep%2 else ((u0,u1,v0,vm),(u0,u1,vm,v1))))
def dump_source():
    s=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificate.cpp')).read()
    a="if(STR&&(strip_curves(l0,l1,t0,t1)||strip_spots(l0,l1,t0,t1))){nstrip++;return;} if(strip(l0,l1,t0,t1)){bad.push_back({l0,l1,t0,t1,-1.});return;} int c=disp(l0,l1,t0,t1);"
    assert s.count(a)==1
    s=s.replace(a,"""if(STR){ if(strip_curves(l0,l1,t0,t1)){printf("cur %.17g %.17g %.17g %.17g\\n",l0,l1,t0,t1);return;} if(strip_spots(l0,l1,t0,t1)){printf("spo %.17g %.17g %.17g %.17g\\n",l0,l1,t0,t1);return;} } if(strip(l0,l1,t0,t1)){printf("st %.17g %.17g %.17g %.17g\\n",l0,l1,t0,t1);return;} int c=999;""")
    b='bad.push_back({l0,l1,t0,t1,(D)c});if(bad.size()%50==1)'
    assert s.count(b)==1
    s=s.replace(b,'if(0)')
    i=s.index(' ifstream f("names"'); j=s.index(' if(getenv("REG"))')
    return s[:i]+' if(TM0<=0&&TM1>=0&&!getenv("NTT"))TT.n=1; /* only for the cut in the middle */\n'+s[j:]
def build(work,s,name='strip'):
    open(os.path.join(work,name+'.cpp'),'w').write(s)
    subprocess.run(['g++','-O2','-march=native','-ffp-contract=off','-frounding-math','-std=c++17','-w','-o',os.path.join(work,name),os.path.join(work,name+'.cpp')],check=True)
    return os.path.join(work,name)
def run(BIN,only=None):
    tot=bad=0; use=collections.Counter(); per={}
    for k in (only or used):
        n,_,te,sg,L,T,nn,e=J[k]
        env={**os.environ,**{a:str(v) for a,v in e.items()},'STRIPS':'1','RW':RW,**({'EXC':str(k)} if k in(6,11,14,112) else {})}
        r=subprocess.run([BIN,'0',str(te),str(sg),'1',*map(str,L+T),'7','1e-7',*map(str,nn)],env=env,capture_output=True,text=True); assert r.returncode==0,(k,r.stderr[-300:])
        B=[l.split() for l in r.stdout.split('\n') if l[:4] in('cur ','spo ') or l[:3]=='st ']; nb=0; ex=None
        for w in B:
            b=tuple(F(float(x)) for x in w[1:]); us=set(); ok=check(k,b,us); nb+=not ok
            for z in us: use[z]+=1
            if not ok and ex is None: ex=w
        if B: print('chart %d: boxes %d (%s) not contained %d %s'%(k,len(B),' '.join('%s:%d'%x for x in sorted(collections.Counter(w[0] for w in B).items())),nb,ex or ''),flush=True)
        tot+=len(B); bad+=nb
    print('TOTAL boxes %d NOT CONTAINED %d; charts used as targets: %s'%(tot,bad,dict(sorted(use.items()))))
    return tot,bad
if __name__=='__main__':
    W=os.path.abspath(sys.argv[1]); os.makedirs(W,exist_ok=True)
    tot,bad=run(build(W,dump_source()),[int(x) for x in os.environ['ONLY'].split(',')] if os.environ.get('ONLY') else None)
    print('RESULT every box left out lies in the charts named' if not bad else 'RESULT %d BOXES NOT CONTAINED'%bad); sys.exit(1 if bad else 0)
