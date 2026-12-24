# One-parameter mirror families. Points e^{i(m t + 2 pi c/6)}, element (m,c), c mod 6. Exact integers.
import itertools, collections
FAM={'AP':[(-2,0),(-1,0),(0,0),(1,0),(2,0)],
     'T3':[(-3,0),(-1,0),(0,0),(1,0),(3,0)],
     'PI':[(1,3),(-1,0),(0,0),(1,0),(-1,3)],      # a = 180-t, -a = 180+t
     'TW':[(0,4),(-1,0),(0,0),(1,0),(0,2)]}       # a = 120
sub=lambda a,b:(a[0]-b[0],(a[1]-b[1])%6)
add=lambda a,b:(a[0]+b[0],(a[1]+b[1])%6)
neg=lambda a:(-a[0],-a[1]%6)
nrm=lambda g:max(g,neg(g))
def systems(X,chord=None,same=None,key=None):
    """minimal systems. chord(i,j): label of chord; bisector key(i,j): label of the line bis(i,j). Returns scalene triples and (key,pairs,circles)"""
    chord=chord or (lambda i,j:nrm(sub(X[i],X[j]))); key=key or (lambda i,j:add(X[i],X[j]))
    n=len(X); T=[t for t in itertools.combinations(range(n),3) if len({chord(i,j) for i,j in itertools.combinations(t,2)})==3]
    lines=collections.defaultdict(list)
    for p in itertools.combinations(range(n),2): lines[key(*p)].append(p)
    axis=(0,0); lines.pop(axis,None)
    out=[]
    for m,ps in [(None,[])]+sorted(lines.items()):
        rest=[t for t in T if not any(set(p)<=set(t) for p in ps)]
        cls=list(ps)+[(i,) for i in range(n) if not any(i in p for p in ps)]
        opts=[]
        for c in cls:
            o={}
            for t in rest:
                if set(c)&set(t):
                    for i,j in itertools.combinations(t,2): o.setdefault(chord(i,j),set()).add(t)
            opts.append([(c,g,frozenset(s)) for g,s in o.items()])
        for ch in itertools.product(*[[None]+o for o in opts]):
            ch=[y for y in ch if y]
            if len(set().union(*[y[2] for y in ch]))<len(rest): continue
            if any(len(set().union(*[y[2] for y in ch if y is not z]))==len(rest) for z in ch): continue
            out.append((m,ps,tuple((y[0][0],y[1]) for y in ch)))
    return T,out
if __name__=='__main__':
    for f,X in FAM.items():
        T,S=systems(X); print(f,'scalene',len(T),'systems',len(S),collections.Counter(((s[0] is not None)+len(s[2])) for s in S))
        # coincidences: m t + c = 0 mod 360 -> special torsion t in (0,180)
        G=sorted({nrm(sub(X[i],X[j])) for i,j in itertools.combinations(range(5),2)}); eq=set()
        for a,b in itertools.combinations(G,2): eq|={sub(a,b),add(a,b)}
        L=sorted({add(X[i],X[j]) for i,j in itertools.combinations(range(5),2)}); 
        for a,b in itertools.combinations(L,2): eq.add(sub(a,b))
        for g in G: eq.add(g)
        ts=set()
        from fractions import Fraction as F
        for m,c in eq:
            if m==0: assert c; continue
            for k in range(-20,20):
                t=F(360*k-60*c,m)
                if 0<t<180: ts.add(t)
        print('   chords',G,'\n   torsion t',[str(t) for t in sorted(ts)])
