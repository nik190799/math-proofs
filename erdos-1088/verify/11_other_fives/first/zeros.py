# Zero test for the claims written by bound.cpp (file claims.txt, sides of Claim C12(ii)): evaluate every claimed zero at ALL
# Galois conjugates (zeta->zeta^k, all signs of the square roots), pi replaced by a formal unit; see Section 7, "The vanishing at t0".
# Records: K (incidence), V (equal coordinate), S (sign of a radicand), E (equal distances), Q (a radicand assumed to vanish at t0).
# The program also asserts that the orders found at k = 1 (order of vanishing of a radicand, shift of a divisor) are the same at
# every conjugate. The bound for the common denominator is checked separately by zeros_den.py, which uses this file.
# usage: zeros.py PART PARTS EVERY [SIDE ...]   (run_all.sh: 0 1 1, every claim). The bound for the sides named after EVERY is not used in the proof;
# the exit status is 0 iff no claim on any other side fails.
import re,sys,math,time
from fractions import Fraction as F
from math import lcm,gcd
from collections import Counter
from flint import acb,acb_series,arb,ctx,fmpq
ctx.prec=6800; ctx.cap=6
TH=arb(10)**(-1800); BIG=arb(10)**(-30)
def isz(x):
    a=abs(x)
    if a<TH: return True
    if a>BIG: return False
    raise Exception('grey '+a.str(8))
def co(s,k): return s[k] if k<s.length() else acb(0)
SER=lambda l: acb_series(l)
mxl=mxE=mnl=0
REC={}; HS={}; MV=[0.0]          # orders found at k=1; largest |E0|, |l0| over all conjugates; largest |value| of the current claim
up=lambda x: float(abs(x).upper())
def rec(kind,key,val,k):
    if k==1 or (kind,key) not in REC: REC[kind,key]=val
    assert REC[kind,key]==val,('order differs between conjugates',kind,key)
def house(key,x): HS[key]=max(HS.get(key,0.0),up(x))
class Emb:
    def __init__(S,t0,dr,L,k): S.t0,S.dir,S.L,S.k=t0,dr,L,k; S.I=acb(0,1 if k%4==1 else -1); S.sc={};S.c={}
    def ang(S,f,q,m):
        key=(f,q,m)
        if key in S.sc: return S.sc[key]
        a=(F(f[0],S.L)+f[1]*S.t0)/q*S.k*2; a-=2*math.floor(a/2); b=2*F(f[1],q)
        z=acb(arb.cos_pi_fmpq(fmpq(a.numerator,a.denominator)),arb.sin_pi_fmpq(fmpq(a.numerator,a.denominator)))
        w=S.I*b.numerator/b.denominator
        e=(SER([0,w]) if m==0 else SER([0,0,w*S.dir])).exp(); ei=(SER([0,-w]) if m==0 else SER([0,0,-w*S.dir])).exp()
        P=e*z; M=ei*z.conjugate(); r=((P+M)*acb(.5),(P-M)*(acb(.5)/S.I)); S.sc[key]=r; return r
    def node(S,z,m):   # returns (base, sqrtpart) : point = base + sg*sqrtpart
        global mxl,mxE
        key=(z[0],z[2])+z[3:]+(m,)
        if key in S.c: return S.c[key]
        ty,sing=z[0],z[2]; f=[(z[i],z[i+1]) for i in range(3,len(z),2)]
        def rt(D):
            global mxE
            if sing==9:
                for j in range(4): assert isz(co(D,j)),'tang'
                return SER([0])
            j=0
            while j<4 and isz(co(D,j)): j+=1
            assert j==0 or (m==0 and j==2) or (m==1 and j in(2,4)),('order',j,m,sing)
            rec('j',key,j,S.k)
            E=[co(D,i) for i in range(j,6)]; house(('E',key),E[0]); mxE=max(mxE,up(E[0]))
            if E[0].real<0: h=SER([-x for x in E]).sqrt()*acb(0,1)
            else: h=SER(E).sqrt()
            if m==0 and j==2 and S.dir<0: h=-1*h   # sqrt(D)=|t-t0|*..., on the left side |t-t0|=-(t-t0)
            return SER([acb(0)]*(j//2)+[co(h,i) for i in range(6-j)])
        if ty==1:
            mm,a,d=f; c,s=S.ang((2*a[0]-mm[0],2*a[1]-mm[1]),2,m); r=S.ang(d,2,m)[1]*2; D=(r-s)*(r+s); S.c[key+('D',)]=D
            if sing in(3,4): return D
            h=rt(D); cw,sw=S.ang(mm,2,m); R=((c*cw,c*sw),(h*cw,h*sw))
        else:
            a,g,u,v,d1,d2=f; l=S.ang(g,2,m)[1]*2; r1=S.ang(d1,2,m)[1]*2;r2=S.ang(d2,2,m)[1]*2; s=r1+r2; num=S.ang(v,4,m)[0]*S.ang(u,4,m)[1]*4
            for j in range(5): assert isz(co(r1-r2-num,j)),'r1-r2'
            den=l;nn=num;j=0
            while isz(co(den,0)): assert isz(co(nn,0)); den=SER([co(den,i) for i in range(1,6)]);nn=SER([co(nn,i) for i in range(1,6)]);j+=1;assert j<3
            mxl=max(mxl,up(co(den,0))); rec('l',key,j,S.k); house(('l',key),co(den,0)); assert m==1 or j<=1,'shift'
            q=nn/den; xi=(q*s+l)*acb(.5); D=(s-l)*(s+l)*((1-q)*(1+q)); S.c[key+('D',)]=D
            if sing in(3,4): return D
            Y=rt(D)*acb(.5); c,sn=S.ang((2*a[0]+g[0],2*a[1]+g[1]),2,m); ca,sa=S.ang(a,1,m); R=((ca-xi*sn,sa+xi*c),(-1*Y*c,-1*Y*sn))
        S.c[key]=R; return R
    def pos(S,z,m,sg): B,H=S.node(z,m); return (B[0]+H[0]*sg,B[1]+H[1]*sg)
    def one(S): return SER([1])
cnt=Counter(); fail=Counter(); ex={}; FS=set()
def zeros(vals,od):
    if getattr(vals[0],'symbolic',False): return [v[j] for v in vals for j in range(od)]   # used by zeros_den.py
    for v in vals:
        for j in range(od): MV[0]=max(MV[0],up(co(v,j)))
    return [isz(co(v,j)) for v in vals for j in range(od)]
HOOK=None   # zeros_den.py: object with new_chart(t0,dir,L) and claim(f,signs,nroots)
def run(f,kind,line,nroots,signs):
    # f(emb,sign tuple)->bool ; signs = actual
    from itertools import product
    MV[0]=0.0; cnt[kind]+=1; ok=True; one=None; al=list(product((1,-1),repeat=nroots))
    for e in EM:   # e.k==1 comes first
        Z=[f(e,sg) for sg in al]; n=len(Z[0]); c=[sum(z[j] for z in Z) for j in range(n)]
        if one is None:
            one=c
            if not all(Z[al.index(tuple(signs))]): fail['ACTUAL '+kind]+=1; FS.add(nm); ok=False
        elif any(x<y for x,y in zip(c,one)): ok=False
    if HOOK: HOOK.claim(f,signs,nroots)
    if ok: return
    fail[kind]+=1; FS.add(nm); ex.setdefault(kind,[])
    if len(ex[kind])<4: ex[kind].append((nm,line.strip()))
def main():
  global nm,EM,th,dr
  TI=[]
  for l in open('sides.txt'):
    w=list(map(int,l.split()[3:13])); TI.append([(w[2*i],w[2*i+1]) for i in range(5)])
  part,parts=int(sys.argv[1]),int(sys.argv[2]); every=int(sys.argv[3]); idx=-1; act=False; st=time.time()
  for l in open('claims.txt'):
    if l[0]=='T':
        idx+=1; _,nm,L=l.split(); act=nm[0]=='M' and idx%parts==part; seen=set(); nodes=[]
        if act:
            mt=re.match(r'\w+@([\d/]+)([+-])',nm); t0=F(mt[1]); L=int(L); th=TI[idx]; dr=1 if mt[2]=='+' else -1
            N=4*lcm(*[(F(a,L)+b*t0).denominator for a,b in th]); EM=[Emb(t0,dr,L,k) for k in range(1,N//2+1) if gcd(k,N)==1]
            REC.clear(); HS.clear()
            if HOOK: HOOK.new_chart(t0,dr,L)
        continue
    if not act: continue
    w=l.split(); z0=w[0]
    if z0=='N': nodes.append(tuple(map(int,w[1:]))); continue
    if l in seen: continue
    seen.add(l); cnt['seen']+=1
    if cnt['seen']%every: continue
    if z0=='K':
        m,od=int(w[1]),int(w[2]); i=w.index('C') if 'C' in w else w.index('L'); z=tuple(map(int,w[3:i])); f=list(map(int,w[i+1:]))
        def T(e,sg):
            x,y=e.pos(z,m,sg[0] if sg else 1)
            if w[i]=='L': c,s=e.ang((f[0],f[1]),2,m); return zeros([x*s-y*c],od)
            c,s=e.ang((f[0],f[1]),1,m); r=e.ang((f[2],f[3]),2,m)[1]*2; X,Y=x-c,y-s
            return zeros([X,Y,r],1) if od==12 else zeros([X*X+Y*Y-r*r],od)
        run(T,'K',l,0 if z[2]==9 else 1,() if z[2]==9 else (z[1],))
    elif z0=='V':
        m,od,cc=map(int,w[1:4]); i=w.index('|'); z=tuple(map(int,w[4:i])); r=tuple(map(int,w[i+1:]))
        def T(e,sg):
            A=e.pos(z,m,sg[0]); B=e.ang((r[0],r[1]),1,m) if len(r)==2 else e.pos(r,m,sg[1]); return zeros([A[cc]-B[cc]],od)
        run(T,'V',l,1 if len(r)==2 else 2,(z[1],) if len(r)==2 else (z[1],r[1]))
    elif z0=='S':
        z=tuple(map(int,w[1:])); k=z[2]
        run(lambda e,sg: zeros([e.node(z,0)],1 if k==3 else 2),'S',l,0,())
        D=EM[0].node(z,0); c=co(D,1).real*dr if k==3 else co(D,2).real; assert c<0
    elif z0=='Q':   # bound.cpp took a square root assuming that the radicand of this node vanishes to order sing (1 or 2) at t0
        z=tuple(map(int,w[1:])); assert z[2] in (1,2),'Q record'
        zz=(z[0],z[1],4)+z[3:]   # sing 4: node() returns the radicand itself, as a series in t - t0
        run(lambda e,sg: zeros([e.node(zz,0)],z[2]),'Q',l,0,())
    elif z0=='E':
        a,b,p,q=map(int,w[1:5]); za,zb=nodes[a],nodes[b]
        for cl in map(int,w[5:]):
            m,od,s6=cl//1000,(cl//100)%10,cl%100
            def T(e,sg):
                A=e.pos(za,m,sg[0]);B=e.pos(zb,m,sg[1]); vs=[]
                for s in (s6//6,s6%6):
                    if s<4:
                        x,y=(A,B)[s//2]; pp=(p,q)[s%2]
                        if pp<5: c,sn=e.ang(th[pp],1,m); x,y=x-c,y-sn
                        vs.append(x*x+y*y)
                    elif s==4: vs.append(e.one() if q==5 else (e.ang((th[q][0]-th[p][0],th[q][1]-th[p][1]),2,m)[1]*2)**2)
                    else: x,y=A[0]-B[0],A[1]-B[1]; vs.append(x*x+y*y)
                return zeros([vs[0]-vs[1]],od)
            run(T,'E',l,2,(za[1],zb[1]))
  print('part',part,'checked',dict(cnt),'not zero at every conjugate/sign',dict(fail),'max|l0| %g max|E0| %g'%(mxl,mxE),'time %.0f'%(time.time()-st))
  for k in ex: print(k,ex[k][:3])

if __name__=='__main__':
    main(); print('sides with a failed claim:',sorted(FS)); bad=FS-set(sys.argv[4:]); print('RESULT','OK' if not bad else 'FAILED','sides left to the second program:',sorted(FS)); sys.exit(1 if bad else 0)
