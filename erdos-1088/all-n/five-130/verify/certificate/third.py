# Third program for the certificate, written separately from the other two, from the statements of Section 7 alone: this part rebuilds the inequalities and checks Lemmas 16 and 20; classes.cpp
# lists the models up to renaming, evaluate.cpp computes V(H) for each of them. usage: third.py cert.json FOLDER [changes NAME=VALUE: N, K5, K6 (largest number of mirrored pairs at a line with 5 or 6
# points; K5=-1: no line with 5 points), fact=i,x or cut=i,x (multiplier i times x), line=p,u,v]     writes the input of evaluate.cpp to FOLDER
import sys,json,math,struct
from fractions import Fraction as F
import numpy as np
from math import comb,lcm
cert=json.load(open(sys.argv[1]));W=sys.argv[2];mut=dict(a.split('=',1) for a in sys.argv[3:])
N=int(mut.get('N',cert['N']));K6=int(mut.get('K6',cert['K6']));K5=int(mut.get('K5',-1))
U=2**cert['unit_bits'];Lb=cert['L_bits'];a0=F(cert['a0'])
names=['F%d'%i for i in range(1,10)]
assert [k for k,v in cert['facts']]==names; yi=[v for k,v in cert['facts']]
if 'fact' in mut: i,v=mut['fact'].split(',');yi[int(i)]=int(float(v)*yi[int(i)])
cuts=cert['rooted']
if 'cut' in mut: i,v=mut['cut'].split(',');cuts[int(i)][4]=int(float(v)*cuts[int(i)][4])
assert all(v>=0 for v in yi) and all(c[4]>=0 for c in cuts),'negative multiplier'
C=comb(N,2);D=F(C*(N-2)*(N-3),4);r=F(28,5)*D/(N-2)
sc=[F(6),r,8*F(28,5)**2*D/(N-2)**2,F(30),F(30),F(5),F(5),F(40),F(4)]
y=[F(v,U)/s for v,s in zip(yi,sc)]
Y0=(N-1)*(a0+1);w=16*Y0/(N*(N-1))
# left sides as coefficients of q_i, right sides const + L[f]
n=[60,45,360,20,120]+[360]*6
q=[F(0)]*11; const=F(0)
E2=(N-2)*(N-3)
def add(i,c): q[i]+=c
add(0,y[0]*(N-2))
add(1,y[1]*D);          const+=y[1]*C*(F(N,4)-F(1,2))
add(1,y[2]*w*D);add(2,-y[2]*8*D);add(3,-y[2]*6*comb(N,3)); const+=y[2]*(N*Y0**2/(N-1)+2*C-w*C/2)
add(5,y[3]*E2)
add(6,y[4]*E2);add(4,y[4]*(N-2))
add(7,y[5]*E2);add(8,y[6]*E2)
add(9,-y[7]*E2)
add(10,y[8]*E2);        const+=4*y[8]
cmk=y[0]+y[1]*C*(F(N,4)-1)+y[2]*(4-w)*C+6*y[4]+y[5]+y[6]
f=lambda m,k: cmk*m*k+y[3]*m*(m-1)*k-2*y[7]*k*(k-1)
p,u,v=[F(x) for x in cert['line']]
if 'line' in mut: p,u,v=[F(x) for x in mut['line'].split(',')]
assert v>=0
tight=None;bad=[]
cap=lambda m:min((N-m)//2,{5:K5,6:K6}.get(m,10**9))
assert f(0,0)==0==f(1,0)
for m in range(7):
    for k in range(cap(m)+1):
        s=p*k+u*F(m*(m-1),2)+(v*(m-3) if m>=2 else 0)-f(m,k)
        if s<0: bad.append((m,k,float(s)))
        if tight is None or s<tight[0]: tight=(s,m,k)
theta=const+p+u-3*v/C
print('N',N,'K5',K5,'K6',K6,'Lemma16','OK' if not bad else 'FAILS at %d (m,k), e.g. %s'%(len(bad),bad[:3]),'theta %.12f'%float(theta),'const %.6f p,u,v %s'%(float(const),(p,u,v)))
if bad and 'force' not in mut: sys.exit('NOT CLOSED: Lemma 16 fails')
# ---- rooted
P3=[(0,1),(0,2),(1,2)]
def pairs(s): return [(i,j) for i in range(s) for j in range(i+1,s)]
R=[];mism=0;stat={}
for cut in cuts:
    pat,c1,c2,cc,mu=cut
    s={3:3,6:4,10:5}[len(pat)];prs=pairs(s)
    seen=-1
    for t in pat: assert t<=seen+1; seen=max(seen,t)
    col={}
    for (i,j),t in zip(prs,pat): col[i,j]=col[j,i]=t
    conds=[]
    for c in (c1,c2):
        if c==-1: continue
        if c<64:
            i,j=divmod(c,8); assert i!=j and max(i,j)<s; conds.append(('L',i,j))
        else:
            i,t=divmod(c-64,16); assert i<s and 0<=t<=seen; conds.append(('C',i,t))
    def ok(x,cd):
        if cd[0]=='L': return x not in cd[1:] and col[x,cd[1]]==col[x,cd[2]]
        return x!=cd[1] and col[x,cd[1]]==cd[2]
    kinds=''.join(sorted(c[0] for c in conds))
    if kinds=='L': nn=6
    elif kinds=='C': nn=20
    elif kinds=='LL':
        a,b=conds; assert set(a[1:])!=set(b[1:]); nn=1
        i,j=a[1:];k,l=b[1:]
        if len({i,j,k,l})==4: assert not(col[i,k]==col[j,l] and col[i,l]==col[j,k]),'same line possible'
    elif kinds=='CL': nn=2
    elif kinds=='CC': assert conds[0][1]!=conds[1][1]; nn=2
    else: assert 0
    np_=sum(all(ok(x,cd) for cd in conds) for x in range(s))
    c=max(0,nn-np_)
    if c!=cc: mism+=1
    stat[kinds]=stat.get(kinds,0)+1
    R.append((s,pat,c1,c2,c,F(mu,U)))
print('rooted',len(R),stat,'constants differing from file:',mism)
if mism: sys.exit('NOT CLOSED: constant of Lemma 20')
# ---- squares, exact: common denominator M
PP=comb(N-2,2)
om=[F(comb(3,t)*comb(N-3,3-t),comb(N,3))/[20,180,180,20][t] for t in range(4)]
assert sum(o*k for o,k in zip(om,[20,180,180,20]))==1
wp=[F(1,180*PP),F(2*(N-4),720*PP),(1-F(2*N-7,PP))/180]
assert 180*wp[0]+720*wp[1]+180*wp[2]==1
wf=[F(1,360*2*(N-4)),(1-F(1,N-4))/360]
M=1
for x in om+wp+wf: M=lcm(M,x.denominator)
def vecs(o):
    L=np.array(o['L'],dtype=np.int64);G=np.zeros((len(o['code']),L.shape[1]),dtype=np.int64)
    for a,st in enumerate(o['states']):
        for row,fac in st: G[a]+=fac*L[row]
    assert len(set(o['code']))==len(o['code'])==len(o['states'])
    gm=int(np.abs(G).max()); assert gm*gm*L.shape[1]<2**62
    return G@G.T
sq=cert['squares']
gt=vecs(sq['triple']);assert sorted(sq['triple']['code'])==[0,1,2]
def rgs(t):
    d={};return tuple(d.setdefault(x,len(d)) for x in t)
gp=vecs(sq['pair']);cp=sq['pair']['code']
dig=lambda c:tuple(c//6**(5-i)%6 for i in range(6))
idx={dig(c):i for i,c in enumerate(cp)};assert len(idx)==203
# symmetry c<->d: ab ac ad bc bd cd -> ab ad ac bd bc cd ; needs equal vectors: compare via gram |g-g'|^2=0
for d_,i in idx.items():
    assert rgs(d_)==d_
    j=idx[rgs((d_[0],d_[2],d_[1],d_[4],d_[3],d_[5]))]
    assert int(gp[i,i])+int(gp[j,j])-2*int(gp[i,j])==0,'g(a,b;c,d) not symmetric'
SH=2*Lb;unit=M*2**SH   # V is computed in units 1/unit * 2^-X
X=20
fl=lambda x:(x.numerator*unit*2**X)//(x.denominator)
T={3:120,4:360,5:720}
with open(W+'/in.txt','w') as g:
    print(M,X,SH,file=g)
    print(*[fl(q[i]/n[i]) for i in range(11)],file=g)
    print(*[int(x*M) for x in om+wp+wf],file=g)
    print(len(R),file=g)
    for s,pat,c1,c2,c,mu in R:
        print(s,*pat,c1,c2,fl(mu*(N-s)/(T[s]*(6-s))),fl(-mu*c/T[s]),file=g)
    print(theta.numerator*unit*2**X//theta.denominator+1,file=g)
    print(*gt.flatten(),file=g)
    print(*cp,file=g)
    print(len(sq['four']),file=g)
    for o in sq['four']: print(*o['pattern'],len(o['code']),*o['code'],file=g)
gp.astype(np.int64).tofile(W+'/gp.bin')
for i,o in enumerate(sq['four']): 
    assert rgs(o['pattern'])==tuple(o['pattern'])
    vecs(o).tofile(W+'/g4_%d.bin'%i)
assert len({tuple(o['pattern']) for o in sq['four']})==len(sq['four'])
print('unit 1/(%d*2^%d), theta %s'%(M,SH+X,theta if len(str(theta))<80 else float(theta)))
print('CLOSED: input written')
