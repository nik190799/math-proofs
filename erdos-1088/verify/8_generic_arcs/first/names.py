# usage: names.py DIR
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
