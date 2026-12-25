# completeness of ext.cpp for the sizes (2,2,1), (2,2,1,1), (2,2,2), (2,2,2,1), (3,2,1,1): all solutions of the ktab rules + the 5-point lemmas by SAT, up to class symmetry, against the level file
import sys,itertools as I,pickle,numpy as np
from pysat.solvers import Solver
from ktab import rules,lab
OK=[]
def run(vec,fn):
    n=sum(vec); LB=lab(vec); C,s,E,pid=rules(n,1,('iso6','cent','eq4')); S=Solver(name='cadical195',bootstrap_with=C)
    pr=[(a,b) for b in range(1,n) for a in range(b)]
    for a,b in pr: S.add_clause([s[0,a,b] if LB[a]==LB[b] else -s[0,a,b]])
    def L(e,f):
        e=tuple(sorted(e));f=tuple(sorted(f))
        if e==f: return True
        if e[1]==n and f[1]==n: return s[0,e[0],f[0]]
        if e[1]==n or f[1]==n: return False
        return E(pid[e],pid[f])
    for l in pickle.load(open('lib5.pkl','rb'))[1]:
        neq=l[3] if l[0]=='neq' else []; cl=set()
        for p in I.permutations(range(n+1),5):
            c=[];ok=True
            for sg,Q in((-1,l[2]),(1,neq)):
                for e,f in Q:
                    x=L((p[e[0]],p[e[1]]),(p[f[0]],p[f[1]]))
                    if x is True or x is False:
                        if (x is False)==(sg==-1): ok=False
                        continue
                    c.append(sg*x)
                if not ok: break
            if ok: cl.add(tuple(sorted(set(c))))
        for c in cl: S.add_clause(list(c))
    g=[[i for i in range(n) if LB[i]==k] for k in range(len(vec))]; G=[]
    for o in I.permutations(range(len(vec))):
        if any(vec[i]!=vec[j] for i,j in enumerate(o)): continue
        for ps in I.product(*[list(I.permutations(g[i])) for i in o]): G.append([x for c in ps for x in c])
    out=set()
    while S.solve():
        m=set(x for x in S.get_model() if x>0); col={}
        for e in pr:
            for f in col:
                if L(e,f) in m: col[e]=col[f]; break
            else: col[e]=len(col)
        im=set()
        for p in G:
            h={}; im.add(tuple(h.setdefault(col[tuple(sorted((p[a],p[b])))],len(h)) for a,b in pr))
        out.add(min(im))
        for t in im:
            c=[]
            for (e,x),(f,y) in I.combinations(list(zip(pr,t)),2): v=L(e,f); c.append(-v if x==y else v)
            S.add_clause(c)
    F={l.split()[1] for l in open(fn).read().split('\n') if l}; O={''.join(chr(48+x) for x in t) for t in out}
    print(vec,'SAT',len(O),'file',len(F),'equal',O==F,'only SAT',len(O-F),'only file',len(F-O),flush=True); OK.append(O==F)
run((2,2,1),'p_01201.4')
run((2,2,1,1),'p_01230120.5')
run((2,2,2),'e6')
run((2,2,2,1),'p_01230120.6')
run((3,2,1,1),'z6')
sys.exit(0 if all(OK) else 1)
