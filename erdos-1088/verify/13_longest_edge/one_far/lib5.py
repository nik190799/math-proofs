# ALL 5-point colour patterns (partitions of the 10 pairs) in which every 4 points repeat a colour, not all six equal; exact decision by ceg.refute.
import itertools as I,pickle,time,sys
from ceg import refute,canon,cls
ED=list(I.combinations(range(5),2)); ix={}
for i,(a,b) in enumerate(ED): ix[a,b]=ix[b,a]=i
PM=[[ix[p[a],p[b]] for a,b in ED] for p in I.permutations(range(5))]
Q4=[[ix[e] for e in I.combinations(q,2)] for q in I.combinations(range(5),4)]
Q4.sort(key=max)
def rel(r):
    d={}; return tuple(d.setdefault(c,len(d)) for c in r)
def can(r): return min(rel([r[i] for i in p]) for p in PM)
pats=set(); seen=set()
def rec(r):
    k=len(r)
    for q in Q4:
        if max(q)==k-1 and k>0:
            v=[r[i] for i in q]
            if len(set(v)) in(1,6): return
    if k==10:
        t=tuple(r)
        if t in seen: return
        im={rel([t[i] for i in p]) for p in PM}; seen.update(im); pats.add(min(im)); return
    for c in range(max(r,default=-1)+2): rec(r+[c])
t0=time.time(); rec([]); print('patterns',len(pats),'%.0fs'%(time.time()-t0),flush=True)
# subsumption: lemma images as (list of equal index pairs, list of unequal)
lem=[]; ims=[]
def hold(r):
    for eq,ne in ims:
        for p in eq_im[eq,ne]:
            if all(r[a]==r[b] for a,b in p[0]) and all(r[a]!=r[b] for a,b in p[1]): return True
    return False
eq_im={}
def addl(eqs,neq):
    key=(tuple(eqs),tuple(neq)); ims.append(key)
    e=[(ix[a],ix[b]) for a,b in eqs]; n=[(ix[a],ix[b]) for a,b in neq]
    eq_im[key]=list({(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in e)),tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in n))) for p in PM})
    lem.append(('eq',5,list(eqs)) if not neq else ('neq',5,list(eqs),list(neq)))
real=[];und=[];nr=0
for r in sorted(pats,key=lambda r:(-max(r),r)):
    if time.time()-t0>3000: print('TIME'); sys.exit(1)
    if hold(r): nr+=1; continue
    h=cls(5,r); eqs=[(es[0],e) for es in h.values() for e in es[1:]]; rp=[es[0] for es in h.values()]; neq=[]
    x=refute(5,eqs)
    if not x and len(rp)<=6 :
        neq=list(I.combinations(rp,2)); x=refute(5,eqs,neq) if neq else x
    if x:
        nr+=1; i=0
        while i<len(neq):
            t=neq[:i]+neq[i+1:]
            if refute(5,eqs,t,to=1): neq=t
            else: i+=1
        i=0
        while i<len(eqs):
            t=eqs[:i]+eqs[i+1:]
            if t and refute(5,t,neq,to=1): eqs=t
            else: i+=1
        addl(eqs,neq)
    else: (und if x is None else real).append(r)
    if (nr+len(real))%200==0: print(nr,len(real),len(und),len(lem),'%.0fs'%(time.time()-t0),flush=True)
print('refuted',nr,'kept',len(real),'undecided(time)',len(und),'lemmas',len(lem),'%.0fs'%(time.time()-t0))
pickle.dump((None,lem,[real,und]),open('lib5.pkl','wb'))
