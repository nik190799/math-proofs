# control for sat332.py: the surviving (3,2,2) patterns must satisfy every clause of that route (built for (3,2,2)); a pattern must be accepted iff all three of its (2,2,2) subsets are survivors at 6 points
src=open('sat332.py').read(); src=src[:src.index("print('dropped'")].replace("run((3,3,2),None); n=8","run((3,2,2),None); n=7").replace("g=[[0,1,2],[3,4,5],[6,7]]","g=[[0,1,2],[3,4],[5,6]]"); exec(src)
import random; random.seed(1); keep=[l for l in open('q7').read().split('\n') if l]; dr=[l for l in open('e7').read().split('\n') if l and l not in keep]
def ok(l):
    t=l.split()[1]; col=dict(zip(pr,t)); return S.solve(assumptions=[(L(e,f) if col[e]==col[f] else -L(e,f)) for e,f in I.combinations(pr,2)])

Q6={l.split()[1] for l in open('q6').read().split('\n') if l}
def can6(t):
    col=dict(zip(pr,t)); out=[]
    for d in range(3):
        a=[i for i in range(3) if i!=d]; cc=[a,[3,4],[5,6]]; best=None
        for o in I.permutations(range(3)):
            for ps in I.product(*[list(I.permutations(cc[i])) for i in o]):
                p=[x for c in ps for x in c]; h={}; r=tuple(h.setdefault(col[tuple(sorted((p[x],p[y])))],len(h)) for y in range(1,6) for x in range(y))
                if best is None or r<best: best=r
        out.append(''.join(chr(48+x) for x in best) in Q6)
    return all(out)
T=keep+random.sample(dr,1500); a=[(ok(l),can6(l.split()[1])) for l in T]
import collections; print('ctl322 (SAT accepts, all 6-subsets survive):',dict(collections.Counter(a)),'of which among the survivors',dict(collections.Counter(a[:len(keep)])))
sys.exit(0 if all(x==y for x,y in a) else 1)
