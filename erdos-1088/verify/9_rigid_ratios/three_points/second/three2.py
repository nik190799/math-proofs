# three2.py: second program for Claim C12a (Lemma 27(d)), own formulation and arithmetic (python-flint balls), no code in common with first/three.cpp.
# Claim: for t in [t0, pi/3] there is no 5-set M = {O} u {m_1..m_4}, |m_j| < .2, similar to S5 (square+centre), P5 (regular pentagon) or
# P4 (4 vertices of a regular pentagon + centre), with O at any of its 5 points, such that with p_i = e^{i i t} (i=0..3):
#  every 4-set {m_j,p_a,p_b,p_c}, abc in {013,023}, and every 4-set {m_j,m_q,p_a,p_b} (a<b) has two possibly equal distances.
# Variables (s,phi,t): m_j = s e^{i phi} v_j, v_j = X_j - X_o (template on the unit circle).  No lambda variable; distances are compared as
#  D_ja = |m_j-p_a|^2 = 1 - s h_ja, h_ja = 2 Re(conj(p_a) e^{i phi} v_j) - s|v_j|^2;  D=D' <=> h=h' (divided by s exactly);
#  D = C (chord^2) <=> 1 - s h - C = 0; |m_j m_q|^2 = s^2|v_j-v_q|^2 compared with every D and C; C = C' compared too.  ALL alternatives are listed
#  (no use of the bounds .8 < |mp| < 1.2), so this is a weaker-or-equal test than three.cpp's.  s in [0, .2/max|v_j|].
# usage: three2.py t0 [t1] [MINW]   |  three2.py TEST file  (true and false positions, ../test.txt)  |  PLANT=1 (drop the D=C alternatives), PLANT=2 (pairs: only h_ja=h_jb, h_qa=h_qb), PLANT=3 (chords at 1.01 t)
import sys, os, itertools as it
from flint import arb, ctx
ctx.prec=80
PLANT=int(os.environ.get('PLANT','0'))
PI=arb.pi()
def tmpl():
    T={}
    sq=[(arb.cos(PI*k/2),arb.sin(PI*k/2)) for k in range(4)]+[(arb(0),arb(0))]
    pe=[(arb.cos(2*PI*k/5),arb.sin(2*PI*k/5)) for k in range(5)]
    T['S5']=sq; T['P5']=pe; T['P4']=pe[:4]+[(arb(0),arb(0))]
    out=[]
    for nm,X in T.items():
        for o in range(5):   # no symmetry reduction
            V=[(X[j][0]-X[o][0],X[j][1]-X[o][1]) for j in range(5) if j!=o]
            out.append((nm,o,V))
    return out
def nz(x): return not x.contains(0)
def poss(V,s,ph,t):
    # returns False if the box (balls s, ph, t) certainly violates a condition
    c,sn=ph.cos(),ph.sin()
    P=[(arb.cos(i*t),arb.sin(i*t)) for i in range(4)]
    C={}
    for a,b in it.combinations(range(4),2): C[(a,b)]=2-2*arb.cos((b-a)*t*(arb('1.01') if PLANT==3 else 1))
    W=[(c*x-sn*y, sn*x+c*y) for x,y in V]          # e^{i phi} v_j
    n2=[x*x+y*y for x,y in V]
    H=[[2*(W[j][0]*P[a][0]+W[j][1]*P[a][1])-s*n2[j] for a in range(4)] for j in range(len(V))]
    if any((s*s*n2[j]-arb(.04)).lower()>=0 for j in range(len(V))): return False   # |m_j| < .2 (lower() is a rigorous lower bound)
    for j in range(len(V)):
        for tri in ((0,1,3),(0,2,3)):
            alts=[H[j][a]-H[j][b] for a,b in it.combinations(tri,2)]
            if PLANT!=1: alts+=[1-s*H[j][x]-C[(a,b)] for x in tri for a,b in it.combinations(tri,2)]
            alts+=[C[p]-C[q] for p,q in it.combinations(list(it.combinations(tri,2)),2)]
            if all(nz(z) for z in alts): return False
    for j,q in it.combinations(range(len(V)),2):
        dm=s*s*((V[j][0]-V[q][0])**2+(V[j][1]-V[q][1])**2)
        for a,b in it.combinations(range(4),2):
            hs=[H[j][a],H[j][b],H[q][a],H[q][b]]
            alts=[x-y for x,y in it.combinations(hs,2)] if PLANT!=2 else [hs[0]-hs[1],hs[2]-hs[3]]
            if PLANT!=1: alts+=[1-s*h-C[(a,b)] for h in hs]
            alts+=[dm-(1-s*h) for h in hs]+[dm-C[(a,b)]]
            if all(nz(z) for z in alts): return False
    return True
def ball(lo,hi): return arb((lo+hi)/2,(hi-lo)/2*(1+1e-12)+1e-300)
def search(V,t0,t1,minw,cap=10**6):
    smax=0.2/max(float((x*x+y*y).sqrt().lower()) for x,y in V)*1.0000001
    st=[(0.0,smax,0.0,6.283185307179587,t0,t1)]; n=0; op=[]
    while st:
        b=st.pop(); n+=1
        if n>cap: return n,['CAP']
        s0,s1,f0,f1,u0,u1=b
        if not poss(V,ball(s0,s1),ball(f0,f1),ball(u0,u1)): continue
        w=[(s1-s0)/0.35,(f1-f0)/6.2832,(u1-u0)/0.025]; k=max(range(3),key=lambda i:w[i])
        if w[k]<minw: op.append(b); 
        if w[k]<minw:
            if len(op)>50: return n,op
            continue
        m=(b[2*k]+b[2*k+1])/2; l=list(b); r=list(b); l[2*k+1]=m; r[2*k]=m; st.append(tuple(l)); st.append(tuple(r))
    return n,op
if sys.argv[1]=='TEST':
    # format of the test file: tag t s np (rho alpha)*np; m = s rho e^{2 pi i (alpha+.3)}, p_i at angle (i-1.5)t.  Here p_i = e^{i i t}: rotate m by 1.5t.
    from collections import Counter; R=Counter()
    for l in open(sys.argv[2]):
        f=l.split(); tag=f[0]; t=float(f[1]); s=float(f[2]); n=int(f[3]); V=[]
        for j in range(n):
            rho=arb(f[4+2*j]); al=arb(f[5+2*j]); V.append((rho*arb.cos(2*PI*al),rho*arb.sin(2*PI*al)))
        ph=2*PI*arb('0.3')+arb(1.5)*arb(f[1])
        e=1e-9; r=poss(V,arb(s,e*s),ph+arb(0,e),arb(f[1])+arb(0,e*1e-2))
        R[(tag,'kept' if r else 'refused')]+=1
    for k in sorted(R): print(k,R[k])
    sys.exit()
t0=float(sys.argv[1]); t1=float(sys.argv[2]) if len(sys.argv)>2 else 1.0471975511965979; minw=float(sys.argv[3]) if len(sys.argv)>3 else 1e-4
tot=0
for nm,o,V in tmpl():
    n,op=search(V,t0,t1,minw); tot+=len(op)
    print(nm,'o=%d'%o,'boxes',n,'open',len(op),('e.g. s %.5f phi %.5f t %.6f'%(op[0][0],op[0][2],op[0][4]) if op and op[0]!='CAP' else ''),flush=True)
print('CLOSED' if tot==0 else 'NOT CLOSED')
