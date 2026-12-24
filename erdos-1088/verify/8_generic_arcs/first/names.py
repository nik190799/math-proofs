# usage: names.py DIR.  Writes DIR/names0.txt, names1.txt, names2.txt (families sym, in, out): first the names of points on no bisector
# (pairs of circles), then the names of points on a bisector that is not free (the line through O and one circle).
import os,sys
# name systems for four points; angles = integer forms (p,q) meaning p*x+q*y.  shapes:
#  sym : -a,-b,b,a  (x=a,y=b)      ap: 0,u,2u,v (x=u,y=v), v in (0,u) ("in") or v>2u ("out")
import itertools
SH={'sym':[(-1,0),(0,-1),(0,1),(1,0)],'ap':[(0,0),(1,0),(2,0),(0,1)]}
T3=list(itertools.combinations(range(4),3))
def nrm(g): return max(g,(-g[0],-g[1]))
def gap(E,i,j): return nrm((E[i][0]-E[j][0],E[i][1]-E[j][1]))
def setup(sh):
    E=SH[sh]; tr=[t for t in T3 if len({gap(E,i,j) for i,j in itertools.combinations(t,2)})==3]
    cir=sorted({(i,gap(E,*p)) for t in tr for i in t for p in itertools.combinations(t,2)})
    cov={c:frozenset(k for k,t in enumerate(tr) if c[0] in t and any(gap(E,*p)==c[1] for p in itertools.combinations(t,2))) for c in cir}
    full=len(tr); assert all(len(cov[c])<full for c in cir), 'single circle serves all'
    pairs=[]
    for c,d in itertools.combinations(cir,2):
        if c[0]==d[0] or c[1]==d[1]: continue
        two=len(cov[c]|cov[d])==full
        q=None
        for e in(1,-1):
            for f in(1,-1):
                u=tuple(E[c[0]][k]+e*c[1][k] for k in(0,1)); v=tuple(E[d[0]][k]+f*d[1][k] for k in(0,1))
                if u==v: assert q is None; q=u
        # third circles completing the cover (minimal use): centres different from both
        oth=[x for x in cir if x[0] not in(c[0],d[0])]
        comp=[] 
        if not two:
            comp=[(x,) for x in oth if len(cov[c]|cov[d]|cov[x])==full]
            comp+=[(x,y) for x,y in itertools.combinations(oth,2) if x[0]!=y[0] and len(cov[c]|cov[d]|cov[x]|cov[y])==full and (x,) not in comp and (y,) not in comp]
        if two or comp: pairs.append((c,d,q,two,comp))
    return E,tr,cir,cov,pairs
# ---------- writes the lists names0.txt, names1.txt, names2.txt (families sym, in, out).  forms: tau_k = A + B t (positions in units of the span L)
from fractions import Fraction as F
# fam 0 sym {0,(1-t)/2,(1+t)/2,1}, t in(0,1); fam 1 ap-in {0,1/2,1,t}, t in(0,1/2); fam 2 ap-out {0,t,2t,1}, t in(0,1/2)
FAM=[('sym',lambda f:(F(f[0],2),F(f[1],2)),F(1,2)),('ap',lambda f:(F(f[0],2),F(f[1])),0),('ap',lambda f:(F(f[1]),F(f[0])),0)]
for n,(sh,conv,off) in enumerate(FAM):
    E,tr,cir,cov,pairs=setup(sh)
    pos=[(conv(e)[0]+off,conv(e)[1]) for e in E]
    # order points by position (ap-in: 0,t,1/2,1)
    tv=F(1,10); srt=sorted(range(4),key=lambda k:pos[k][0]+pos[k][1]*tv); inv={k:i for i,k in enumerate(srt)}
    fl=lambda f:'%.17g %.17g'%(float(f[0]),float(f[1]))
    def g(f):
        u=conv(f); return u if u[0]+u[1]*tv>0 else (-u[0],-u[1])
    gaps=sorted({c[1] for c in cir}); allg=[g(x) for x in gaps]
    out=[]
    for c,d,q,two,comp in pairs:
        if inv[c[0]]>inv[d[0]]: c,d=d,c
        qq=None if q is None else (conv(q)[0]+off,conv(q)[1])
        ci=lambda c:'%d %d'%(inv[c[0]],gaps.index(c[1]))
        out.append(' '.join([ci(c),ci(d),'1 '+fl(qq) if qq else '0 0 0',str(int(two)),str(len(comp))]+[' '.join([str(len(o))]+[ci(x) for x in o]) for o in comp]))
    with open(os.path.join(sys.argv[1],'names%d.txt'%n),'w') as h:
        h.write('\n'.join(fl(pos[k]) for k in srt)+'\n%d\n'%len(allg)+'\n'.join(fl(x) for x in allg)+'\n%d\n'%len(out)+'\n'.join(out)+'\n')
    print(n,[tuple(map(str,pos[k])) for k in srt],len(allg),len(out))
# ---------- names of points on a bisector of p_i p_j that is not free: (line ij through O, circle (k,g)).  The axis of (sym) bisects two pairs
# and is free (its points are counted separately).  A point z != O on the bisector of p_i p_j is on no other bisector, so its circles serve
# all scalene triples that do not contain both p_i and p_j; (i,g) and (j,g) are the same condition.  The name is the first such circle that
# serves all these triples alone or together with one more circle (different centre, different gap).  rat = 2: the line passes through
# p_q and the circle about p_k has radius |p_k p_q|, so p_q is one of the two common points and only the other one is meant.
for n in range(3):
    fn=os.path.join(sys.argv[1],'names%d.txt'%n); raw=open(fn).read().split('\n')
    pos=[tuple(map(float,raw[k].split())) for k in range(4)]; m=int(raw[4]); G=[tuple(map(float,raw[5+k].split())) for k in range(m)]
    M=int(raw[5+m]); old=raw[6+m:6+m+M]
    def gi(i,j):
        i,j=min(i,j),max(i,j); g=(pos[j][0]-pos[i][0],pos[j][1]-pos[i][1]); return [k for k in range(m) if abs(G[k][0]-g[0])+abs(G[k][1]-g[1])<1e-12][0]
    tr=[t for t in itertools.combinations(range(4),3) if len({gi(*p) for p in itertools.combinations(t,2)})==3]
    gt={t:{gi(*p) for p in itertools.combinations(t,2)} for t in tr}
    lines={}
    for i,j in itertools.combinations(range(4),2): lines.setdefault((round(pos[i][0]+pos[j][0],9),round(pos[i][1]+pos[j][1],9)),[]).append((i,j))
    out=[]
    for (sa,sb),prs in lines.items():
        if len(prs)>1: assert n==0; continue                 # the axis of (sym)
        i,j=prs[0]; R=[t for t in tr if not(i in t and j in t)]; at={}
        for t in R:
            for k in t:
                for g in gt[t]:
                    kk=i if k==j else k; at.setdefault((kk,g),set()).add(t)
        at=dict(sorted(at.items(),key=lambda x:(-len(x[1]),x[0])))
        for (k,g),cv in at.items():
            two=len(cv)==len(R); comp=[] if two else [c for c,v in at.items() if c[0]!=k and c[1]!=g and len(cv|v)==len(R)]
            if not two and not comp: continue
            onp=[q for q in range(4) if abs(pos[q][0]*2-sa)+abs(pos[q][1]*2-sb)<1e-9]
            rat=2 if onp and k!=onp[0] and gi(onp[0],k)==g else 0
            pj=j if k==i else k
            out.append(f"{k} {g} {pj} {g} {rat} 0 0 {int(two)} {len(comp)} "+' '.join(f"1 {c[0]} {c[1]}" for c in comp)+f" {i} {j}")
    o=['%s -1 -1'%x for x in old]+out
    open(fn,'w').write('\n'.join(raw[:5+m])+'\n%d\n'%len(o)+'\n'.join(o)+'\n'); print('family',n,'pairs of circles',len(old),'bisector names',len(out),'total',len(o))
