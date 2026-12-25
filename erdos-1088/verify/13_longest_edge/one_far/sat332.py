# second route for (3,3,2): SAT (ktab rules, 5-point lemmas) + the dropped (2,2,2) patterns as clauses (their equalities cannot hold together); all solutions up to symmetry; each is decided by refute()/hull.
import sys,time
src=open('allsat6.py').read(); src=src[:src.index("    out=set()\n")]+"    return S,pr,L,G,LB\n"; exec(src)
from filt import parse,E as EQ,hull
from ceg import refute
t0=time.time(); S,pr,L,G,LB=run((3,3,2),None); n=8
drop=[l for l in open('e6').read().split('\n') if l and l not in set(open('q6').read().split('\n'))]
g=[[0,1,2],[3,4,5],[6,7]]; cl=set(); emb=[]
for o in I.permutations(range(3)):
    for ps in I.product(*[list(I.permutations(g[i],2)) for i in o]): emb.append([x for c in ps for x in c])
for l in drop:
    s_,m,c=parse(l); eq,_,_=EQ(range(6),c)
    for p in emb: cl.add(tuple(sorted({-L((p[e[0]],p[e[1]]),(p[f[0]],p[f[1]])) for e,f in eq})))
for c in cl: S.add_clause(list(c))
print('dropped',len(drop),'clauses',len(cl),'%.0fs'%(time.time()-t0),flush=True); H={}
while S.solve():
    m=set(x for x in S.get_model() if x>0); col={}
    for e in pr:
        for f in col:
            if L(e,f) in m: col[e]=col[f]; break
        else: col[e]=len(col)
    t='00011122 '+''.join(chr(48+col[e]) for e in pr); s_,k,c=parse(t); eq,_,_=EQ(range(8),c)
    r='hull' if hull(s_,8,c) else refute(8,eq,to=10); H[r]=H.get(r,0)+1
    if r is not True and r!='hull': print('NOT REFUTED',t,flush=True)
    for p in G:
        c=[]
        q={e:col[tuple(sorted((p[e[0]],p[e[1]])))] for e in pr}
        first={}
        for e in pr:
            if q[e] in first: c.append(-L(first[q[e]],e))
            else: first[q[e]]=e
        if r is not True:   # hull: block only this pattern
            for e,f in I.combinations(first.values(),2): c.append(L(e,f))
        S.add_clause(c)
    if sum(H.values())%20==0: print(H,'%.0fs'%(time.time()-t0),flush=True)
print('(3,3,2) finished: no more solutions.',H,'%.0fs'%(time.time()-t0)); sys.exit(0 if set(H)<={'hull',True} else 1)
