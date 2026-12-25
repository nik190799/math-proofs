# all numbered versions of the impossible five-point patterns, for ext.cpp: the patterns that contain one of the lemmas in lib5.pkl. Writes bad5.txt.
import itertools as I,pickle
ED=list(I.combinations(range(5),2)); ix={}
for i,(a,b) in enumerate(ED): ix[a,b]=ix[b,a]=i
PM=[[ix[p[a],p[b]] for a,b in ED] for p in I.permutations(range(5))]
Q4=[[ix[e] for e in I.combinations(q,2)] for q in I.combinations(range(5),4)]
im=[]
for l in pickle.load(open('lib5.pkl','rb'))[1]:
    eq=[(ix[a],ix[b]) for a,b in l[2]]; ne=[(ix[a],ix[b]) for a,b in (l[3] if l[0]=='neq' else ())]
    im+=[([(p[a],p[b]) for a,b in eq],[(p[a],p[b]) for a,b in ne]) for p in PM]
def rel(r):
    d={}; return tuple(d.setdefault(c,len(d)) for c in r)
allp=0; bad=set()
def rec(r):
    global allp
    k=len(r)
    for q in Q4:
        if k and max(q)==k-1 and len({r[i] for i in q}) in (1,6): return
    if k==10:
        allp+=1
        if any(all(r[a]==r[b] for a,b in e) and all(r[a]!=r[b] for a,b in n) for e,n in im): bad.add(tuple(r))
        return
    for c in range(max(r,default=-1)+2): rec(r+[c])
rec([])
cl=len({min(rel([r[i] for i in p]) for p in PM) for r in bad})
open('bad5.txt','w').write('\n'.join(''.join(map(str,r)) for r in sorted(bad))+'\n')
print('numbered patterns',allp,'impossible',len(bad),'up to renumbering of the points',cl)
