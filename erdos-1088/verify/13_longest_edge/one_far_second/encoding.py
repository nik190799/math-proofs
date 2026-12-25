# Lemma 34, second program: the clauses.  z = far point; N is split into classes by the distance from z.
# The points are numbered class by class, inside a class by increasing angle at z (all points of N are seen from z in an angle < 60 degrees).
# Variables: ev[i,j]: the pairs number i and j have equal length; lt[p,q]: the angle of p at z is smaller than that of q (a weak order).
import itertools as it
class Enc:
    def __init__(s,sizes,tame=True):
        s.tame=tame   # tame=False: only the rules valid for every plane set with a far point (control)
        s.sizes=sizes; s.n=sum(sizes); s.cl=[]; 
        for i,k in enumerate(sizes): s.cl+=[i]*k
        n=s.n; s.pairs=list(it.combinations(range(n),2)); s.pid={}
        for i,(a,b) in enumerate(s.pairs): s.pid[a,b]=s.pid[b,a]=i
        s.nv=0; s.ev={}; s.C=[]
        for i,j in it.combinations(range(len(s.pairs)),2):
            s.nv+=1; s.ev[i,j]=s.ev[j,i]=s.nv
        # angle order lt(p,q): theta_p<theta_q
        s.lt={}
        for p,q in it.permutations(range(n),2):
            s.nv+=1; s.lt[p,q]=s.nv
        s.rules()
    def E(s,a,b,c,d):
        i,j=s.pid[a,b],s.pid[c,d]
        return None if i==j else s.ev[i,j]
    def rules(s):
        n=s.n; C=s.C; cl=s.cl; m=len(s.pairs); E=s.E; R=range(n); lt=s.lt
        for i,j,k in it.combinations(range(m),3):
            a,b,c=s.ev[i,j],s.ev[j,k],s.ev[i,k]
            C+= [[-a,-b,c],[-a,-c,b],[-b,-c,a]]
        for p,q in it.combinations(R,2):
            C.append([-lt[p,q],-lt[q,p]])
            if cl[p]==cl[q]: C.append([lt[p,q]])
        for p,q,r in it.permutations(R,3):
            C.append([-lt[p,q],-lt[q,r],lt[p,r]])        # transitive
            C.append([lt[p,q],lt[q,r],-lt[p,r]])         # negatively transitive (weak order)
        # transversal triples isosceles
        for p,q,r in it.combinations(R,3) if s.tame else ():
            if len({cl[p],cl[q],cl[r]})==3:
                C.append([E(p,q,p,r),E(p,q,q,r),E(p,r,q,r)])
        # tame
        for Q in it.combinations(R,4):
            P=list(it.combinations(Q,2))
            if s.tame: C.append([E(*e,*f) for e,f in it.combinations(P,2)])
            C.append([-E(*P[0],*e) for e in P[1:]])      # K4 not regular
        # circle about p has <=4 points
        for p in R if s.tame else ():
            for T in it.combinations([q for q in R if q!=p],5):
                C.append([-E(p,T[0],p,t) for t in T[1:]])
        # at most one circumcentre: three points of one class have the centre z
        for T in it.combinations(R,3):
            o=[p for p in R if p not in T]
            if len({cl[t] for t in T})==1:
                for p in o: C.append([-E(p,T[0],p,T[1]),-E(p,T[0],p,T[2])])
            for p,q in it.combinations(o,2):
                C.append([-E(p,T[0],p,T[1]),-E(p,T[0],p,T[2]),-E(q,T[0],q,T[1]),-E(q,T[0],q,T[2])])
        # bisector has at most 3 points of S (z included), reflection rule
        Z=n
        def onb(p,a,b):  # literal list for p on bis(a,b); None impossible, [] true
            if p==Z: return [] if cl[a]==cl[b] else None
            return [E(p,a,p,b)]
        for a,b in it.combinations(R,2):
            o=[p for p in list(R)+[Z] if p not in(a,b)]
            for T in it.combinations(o,4) if s.tame else ():
                L=[onb(t,a,b) for t in T]
                if None in L: continue
                C.append([-x for l in L for x in l])
            for c,d in it.combinations(R,2):
                if (c,d)<=(a,b) or {a,b}&{c,d}: 
                    if (c,d)!=(a,b) and {a,b}&{c,d} and (c,d)>(a,b):
                        # bis(a,b)=bis(a,d) impossible: no two points on both
                        for u,v in it.combinations([p for p in list(R)+[Z] if p not in(a,b,c,d)],2):
                            L=[onb(u,a,b),onb(u,c,d),onb(v,a,b),onb(v,c,d)]
                            if None in L: continue
                            C.append([-x for l in L for x in l])
                    continue
                for u,v in it.combinations([p for p in list(R)+[Z] if p not in(a,b,c,d)],2):
                    L=[onb(u,a,b),onb(u,c,d),onb(v,a,b),onb(v,c,d)]
                    if None in L: continue
                    neg=[-x for l in L for x in l]
                    C.append(neg+[E(a,c,b,d)]); C.append(neg+[E(a,d,b,c)])
                    for w in list(R)+[Z]:   # same line: on one bisector iff on the other
                        if w in(a,b,c,d,u,v): continue
                        x,y=onb(w,a,b),onb(w,c,d)
                        if x is None and y is None: continue
                        for f,g in((x,y),(y,x)):
                            if f is None: continue
                            C.append(neg+[-t for t in f]+(g if g else [])) if g!=[] else None
        # angular rules: same class p<p', q elsewhere: |qp|=|qp'| => theta_p<theta_q<theta_p'
        for p,q in it.combinations(R,2):
            if cl[p]!=cl[q]: continue
            for w in R:
                if w in(p,q): continue
                e=E(w,p,w,q)
                C.append([-e,lt[p,w]]); C.append([-e,lt[w,q]])
        # p<q in one class, u<v in another one: |pv|=|qu| means that the angles pv and qu are equal; this forces u<q and p<v
        for p,q in it.combinations(R,2):
            if cl[p]!=cl[q]: continue
            for u,v in it.combinations(R,2):
                if cl[u]!=cl[v] or (cl[u]!=cl[p] and (u,v)<(p,q)) or {u,v}&{p,q}: continue
                if cl[u]==cl[p]: continue
                e=E(p,v,q,u)
                C.append([-e,lt[u,q]]); C.append([-e,lt[p,v]]) 
