# lattice_claim.py (exact arithmetic): every angle passed to sc() in EVERY chart lies IDENTICALLY in the
# lattice n1*GW[0] + n2*GW[1] that sc() searches, with integers |n1| <= 60, |n2| <= 120.
#
# Angles. base() calls sc() only from pnt(tau), chord(tau) (theta = L*tau/2) and rot(tau), i.e. theta = h*L*tau
# with h in {1, 1/2} and tau = alpha + beta*tpar, where tpar = te + sg*(u^EP2 * t^EP3) and alpha,beta are read
# from names<fam>.txt (the four points pa/pb, the gaps G, the differences of points, and the name data).
# L on the chart: CH=9: L = LC0 + LS*u^EP0*t^EP1 (+ LC0*tpar2/(1-tpar2/2) for LA=3, + LC0*tpar2/(1-tpar2) for LA=2,
# tpar2 = u^EP2*t^EP3);  CH=7 and the (CH=0) charts: L = u.
# Edges: TL is recorded at u = 0 (t free), TT at t = 0 (u free).  setang: kind 0 -> GW = (L/24, 0);
# kind 1/2 (CH=9 without LCV) -> GW = (LC0/24, (L-LC0)/24); kind 3 (LCV=q) -> GW = (LC0*15/q, 0).
# Three cases, each verified below for every recorded edge of every chart:
#  (a) L == 0 identically on the edge  -> every angle is 0, sc() takes its x.z() branch: n1 = n2 = 0.
#  (b) tpar2 == 0 identically on the edge -> tau == A := alpha+beta*te is CONSTANT, so
#      theta = h*A*L = n1*(L/24) [kind 0, n1 = 24hA] = n1*LC0/24 + n2*(L-LC0)/24 [kind 1/2, n1 = n2 = 24hA]
#            = n1*LC0*15/q [kind 3, where L == LC0, n1 = q*h*A/15].
#  (c) LA = 2 or 3 (charts 21,22,68,69) at u = 0: L = LC0/(1-t^2/2) (LA=3) or LC0/(1-t^2) (LA=2), d = L-LC0,
#      and h*L*tau == n1*LC0/24 + n2*d/24 with n1 = 24hA, n2 = 24h(A+2B) (LA=3) resp. 24h(A+B) (LA=2),
#      A = alpha+beta*te, B = beta*sg  (identity in t; proof in Appendix A.1 of the paper).
from fractions import Fraction as F
import json,sys,os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')+'/'   # the folder 8_generic_arcs/first
J=json.load(open(D+'charts.json'))
def names(fam):
    w=open(D+'names%d.txt'%fam).read().split(); p=0
    def nx():
        nonlocal p; p+=1; return w[p-1]
    pa=[];pb=[]
    for k in range(4): pa.append(F(nx())); pb.append(F(nx()))
    m=int(nx()); G=[(F(nx()),F(nx())) for _ in range(m)]; m=int(nx()); nm=[]
    for _ in range(m):
        i,g,j,hh,rat=[int(nx()) for _ in range(5)]; qa,qb=F(nx()),F(nx()); two=int(nx()); c=int(nx())
        for _ in range(c):
            q=int(nx()); [nx() for _ in range(2*q)]
        li,lj=int(nx()),int(nx()); nm.append((i,j,rat,qa,qb,li,lj))
    return pa,pb,G,nm
NMC={f:names(f) for f in range(3)}
def taus(fam):
    pa,pb,G,nm=NMC[fam]
    T=[(F(1),a,b) for a,b in zip(pa,pb)]+[(F(1,2),a,b) for a,b in G]
    T+=[(F(1,2),pa[j]-pa[i],pb[j]-pb[i]) for i in range(4) for j in range(i+1,4)]
    for (i,j,rat,qa,qb,li,lj) in nm:
        if li>=0:   # point on the bisector of p_li, p_lj: base() uses rot/pnt at the middle and pnt at p_i minus the middle
            ma,mb=(pa[li]+pa[lj])/2,(pb[li]+pb[lj])/2; T+=[(F(1),ma,mb),(F(1),pa[i]-ma,pb[i]-mb)]
        elif rat: T+=[(F(1),qa,qb),(F(1),pa[i]+pa[j],pb[i]+pb[j])]
        else:   T+=[(F(1),(pa[i]+pa[j])/2,(pb[i]+pb[j])/2)]
    return T
CH=[int(x) for x in sys.argv[1:]] or [k for k in range(len(J)) if k not in (0,1,25,26,46,47,48) and not 113<=k<=118]
bad=0; rows=[]
for k in CH:
    name,fam,te,sg,L,T,n,e=J[k]; te=F(te); sg=F(sg); ch=e.get('CH',0)
    EP=[int(x) for x in e['EP'].split(',')] if 'EP' in e else [1,0,0,1]
    LA=e.get('LA',0); LCV=e.get('LCV',0); kind=1 if LCV==120 else 3 if LCV else (1 if ch==9 else 0)
    edges=[]
    if ch and not e.get('NOU') and ch!=3 and ((L[0]<=0<=L[1]) or e.get('FU')): edges.append('u=0')
    if not e.get('NTT') and ((T[0]<=0<=T[1]) or e.get('FT')): edges.append('t=0')
    if not ch and L[0]<=0: edges.append('u=0')
    if not ch and T[0]<=0<=T[1]: edges.append('t=0')
    for ed in edges:
        # exponent of the vanishing variable in L's non-constant part and in tpar2
        vz=0 if ed=='u=0' else 1                      # index of the variable that is 0 on this edge
        e2=EP[2+vz]                                    # exponent of that variable in tpar2 = u^EP2 t^EP3
        Lzero = (ch!=9 and ed=='u=0')                  # CH=7: L = u, so L == 0 on this edge
        case=None
        if Lzero: case='a'
        elif LA and e2==0 and ed=='u=0':
            case='c'                                   # fold charts at u=0: tpar2 = t^2 is free and L has a denominator
            # the identity of case (c) needs tpar2 = t^2 (so EP3 = 2) and a non-constant part of L that vanishes at u = 0
            assert EP[3]==2, 'chart %d: case (c) needs EP3 = 2, got EP %s'%(k,EP)
            assert EP[0]>0, 'chart %d: case (c) needs EP0 > 0, got EP %s'%(k,EP)
        elif LA in (4,5,7) and ed=='t=0' and EP[3]>0 and EP[1]==0: case='d'   # edge T=0 of a chart along a unit-chord curve: a=0, x=u^EP0 free, L=LC0+-x
        elif LA in (4,5): case='b' if e2>0 and EP[vz]>0 else 'FAIL'   # t-te = (c x - 2 a)/L with x=u^EP0 t^EP1, a=u^EP2 t^EP3: both 0 on the edge
        elif e2>0: case='b'
        else: case='FAIL(tpar2 not constant and not a fold edge)'
        mx1=mx2=0; ok=True
        for h,al,be in taus(fam):
            A=al+be*te; B=be*sg
            if case=='a': n1=n2=F(0)
            elif case=='b':
                if kind==3: n1=F(LCV)*h*A/15; n2=F(0)
                else: n1=24*h*A; n2=n1 if kind else F(0)
            elif case=='c': n1=24*h*A; n2=24*h*(A+2*B) if LA==3 else 24*h*(A-B) if LA==6 else 24*h*(A+B)   # LA=6: L = L0/(1+t), so h L (A+Bt) = h A L0 + h (A-B)(L-L0)
            elif case=='d':   # t-te = c*d/L with d = L-LC0: LA5 x=d, t=(4/5)x/L; LA7 x=d, t=-(4/3)x/L; LA4 x=-d, t=-(2/3)x/L=(2/3)d/L. h L (A+B c d/L) = hA LC0 + h(A+cB) d
                c={5:F(4,5),7:F(-4,3),4:F(2,3)}[LA]; n1=(F(LCV)*h*A/15) if kind==3 else 24*h*A; n2=24*h*(A+c*B)
            else: ok=False; break
            if n1.denominator!=1 or n2.denominator!=1 or abs(n1)>60 or abs(n2)>120: ok=False; print('FAIL',k,ed,h,al,be,n1,n2)
            mx1=max(mx1,abs(n1)); mx2=max(mx2,abs(n2))
        if not ok: bad+=1
        rows.append('chart %2d %-4s case %s kind %d max|n1| %3s max|n2| %3s %s'%(k,ed,case,kind,mx1,mx2,'OK' if ok else 'FAIL'))
print('\n'.join(rows))
print('different angles per family',[len(set(taus(f))) for f in range(3)])
print('charts',len(CH),'edges',len(rows),'failures',bad)
sys.exit(1 if bad else 0)
