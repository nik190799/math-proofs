# pentagon_third.py: third encoding (Glucose) for 3, 3, 3, 3 points in discs of radius .0533 about four vertices of the regular pentagon with the diagonal 1, with controls (satisfiable).
import itertools as I, math, sys
from pysat.solvers import Glucose4
def run(sz,R,omit=()):
    r=1/(2*math.sin(math.radians(72))); P=[(r*math.cos(2*math.pi*k/5),r*math.sin(2*math.pi*k/5)) for k in range(4)]
    c=[i for i,k in enumerate(sz) for _ in range(k)]; N=range(len(c)); E=[frozenset(e) for e in I.combinations(N,2)]
    typ=lambda e:round(math.dist(*[P[c[x]] for x in e]),3) if len({c[x] for x in e})>1 else 0
    side=2*r*math.sin(math.pi/5); assert min(side,1-side)>4*R
    v={}; S=Glucose4()
    for e,f in I.combinations(E,2):
        if typ(e)==typ(f): v[e,f]=v[f,e]=len(v)//2+1
    q=lambda a,b,x,y:(True if {a,b}=={x,y} else v.get((frozenset((a,b)),frozenset((x,y))),False))
    def rule(neg,pos=()):
        o=[]
        for l in neg:
            if l is False: return
            if l is not True: o.append(-l)
        for l in pos:
            if l is True: return
            if l is not False: o.append(l)
        S.add_clause(o)
    for a,b,d in I.permutations(E,3):
        if typ(a)==typ(b)==typ(d): S.add_clause([-v[a,b],-v[b,d],v[a,d]])
    for Q in I.combinations(N,4):
        e=[tuple(x) for x in I.combinations(Q,2)]
        if 'tame' not in omit: rule([],[q(*a,*b) for a,b in I.combinations(e,2)])
        rule([q(*e[0],*b) for b in e[1:]])
    for a,b,d in I.combinations(N,3):
        if c[a]==c[b]==c[d]: rule([],[q(a,b,a,d),q(a,b,b,d),q(a,d,b,d)])
    for x in N:
        for Q in I.combinations([y for y in N if y!=x],5): rule([q(x,Q[0],x,y) for y in Q[1:]])
        for Q in I.combinations([y for y in N if c[y]!=c[x]],4): rule([q(x,Q[0],x,y) for y in Q[1:]])  # vertices of a pentagon are seen in 108 deg + 2*asin(2R/side) < 180
    assert 108+2*math.degrees(math.asin(2*R/side))<180
    for a,b in I.combinations(N,2):
        O=[z for z in N if z not in(a,b)]
        for Q in I.combinations(O,4): rule([q(z,a,z,b) for z in Q])
        M=[(P[c[a]][i]+P[c[b]][i])/2 for i in(0,1)]
        for z,w in I.combinations(O,2):
            if c[z]!=c[w]:
                T=[M,P[c[z]],P[c[w]]]; ar=abs((T[1][0]-T[0][0])*(T[2][1]-T[0][1])-(T[1][1]-T[0][1])*(T[2][0]-T[0][0]))
                if ar/max(math.dist(x,y) for x,y in I.combinations(T,2))>2*R+1e-9: rule([q(z,a,z,b),q(w,a,w,b)])
    for z,w in I.combinations(N,2):
        O=[x for x in N if x not in(z,w)]
        for a,b,d in I.combinations(O,3): rule([q(z,a,z,b),q(z,b,z,d),q(w,a,w,b),q(w,b,w,d)])
        for (a,b),(d,e) in I.combinations(list(I.combinations(O,2)),2):
            if len({a,b,d,e})==4:
                L=[q(z,a,z,b),q(w,a,w,b),q(z,d,z,e),q(w,d,w,e)]; rule(L,[q(a,d,b,e)]); rule(L,[q(a,e,b,d)])
    return 'SAT' if S.solve() else 'UNSAT'
ok=True
for a,w in ((((3,3,3,3),.0533),'UNSAT'),(((3,3,3,3),.0533,('tame',)),'SAT'),(((3,2,2,2),.0533),'SAT'),(((2,2,2,2),.0533),'SAT')): r=run(*a); ok&=r==w; print(a,r,flush=True)
print('RESULT','as expected' if ok else 'NOT AS EXPECTED'); sys.exit(not ok)
