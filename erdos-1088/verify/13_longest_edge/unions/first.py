# first.py PATTERNS N SECONDS RADIUS: Lemma 47 with weaker rules (clauses.py; Glucose), a further check of some of the patterns. No N points of S lie in the union of the discs of the given radius about the points of the pattern
# (S tame, (H1), |S| >= 16, a and b in S). Patterns: pent (P), rhomb (R), T2a, T2b, L5 (fifths), L3 (thirds), Q366 (Q), star (PG), H.
# All size vectors with sum N (entries <= 5; no two occupied discs whose centres have distance > 1 + 2 RADIUS; a and b occupied) are listed; each contains a smaller vector found
# unsatisfiable. A solver call that reaches its limit of conflicts counts as satisfiable. L39=1 (default): Lemma 39 (5 points and >= 4 points in two discs) is used as well.
import sys,math,time,itertools as it
import clauses as s
from pysat.solvers import Solver
h=math.sqrt(3)/2; q=(math.sqrt(3)-1)/2; k=(2-math.sqrt(3))/2
PAT={
 'pent':s.PT['pent'],
 'rhomb':s.PT['rhomb'],
 'T2a':[(0,0),(1,0),(.5,0),(.25,h/2),(.75,h/2),(.25,-h/2),(.75,-h/2)],
 'T2b':[(0,0),(1,0),(.5,0),(.25,h/2),(.75,h/2),(.5,h)],
 'L5':[(i/5,0) for i in (0,5,1,2,3,4)],
 'Q366':[(0,0),(1,0),(.5,0),(.5,.5),(.5,-.5),(.5-q/2,q/2),(.5+q/2,q/2),(.5-q/2,-q/2),(.5+q/2,-q/2)],
 'L3':[(0,0),(1,0),(1/3,0),(2/3,0)],
 'H':[(0,0),(1,0),(.5,1-h),(1-h,.5),(1-h,-.5),(.5,h-1),(.5,h),(h,.5),((3-2*h)/2,q),((3-2*h)/2,-q)],
}
C=(.5,math.tan(math.pi/10)/2); U=.5/math.cos(math.pi/10); on=lambda r,u:(.5+r*math.cos(math.pi*u/10),C[1]+r*math.sin(math.pi*u/10))
PAT['star']=[(0,0),(1,0)]+[on(U,u) for u in (15,3,7)]+[on(-U*(3-math.sqrt(5))/2,u) for u in (11,19,15,3,7)]+[C]   # vertices, crossings of the diagonals, centre
assert math.dist(on(U,11),(0,0))<1e-9 and math.dist(on(U,19),(1,0))<1e-9
L39=int(__import__('os').environ.get('L39','1'))
BUD=int(__import__('os').environ.get('BUD','1000000')) # conflicts; a call without an answer counts as SAT
class Lem:
    def __init__(L,P,cap=5):
        L.P=P; s.PT['x']=P; L.M,lev,L.D=s.macro(P); L.m=len(P); s.TOL=math.asin(s.E/lev[1])+.005; L.lev=lev; L.calls=0; L.unk=0; L.cap=cap
        an=[]
        for a in range(L.m):
            for b,c in it.combinations([x for x in range(L.m) if x!=a],2):
                f=lambda u:math.atan2(P[u][1]-P[a][1],P[u][0]-P[a][0]); t=abs(f(b)-f(c))%math.pi; an.append(min(t,math.pi-t))
        L.gap=min(b-a for a,b in zip(lev,lev[1:])); L.bad=[(i,j) for i in range(L.m) for j in range(i) if L.D[i,j]>1+s.E]
        L.G=[g for g in s.syms(P)]; L.G=[g for g in L.G if {g[0],g[1]}=={0,1}]; L.memo={}; L.core=[]
    def sat(L,v):
        c=max(tuple(v[i] for i in g) for g in L.G)
        if c not in L.memo:
            L.calls+=1; cl,_,_=s.cnf(L.P,c,'TIC4cBO')
            with Solver(name='glucose4',bootstrap_with=cl) as S: S.conf_budget(BUD); z=S.solve_limited(); L.memo[c]=z is not False; L.unk+=z is None
        return L.memo[c]
    def run(L,N,lim=600):
        import numpy as np
        t0=time.time(); V=np.zeros((1,0),dtype=np.int8)                       # all size vectors with sum N, a and b occupied
        for i in range(L.m):
            V=np.concatenate([np.hstack([V,np.full((len(V),1),x,dtype=np.int8)]) for x in range(1 if i<2 else 0,L.cap+1)]); s_=V.sum(1); V=V[(s_<=N)&(s_+5*(L.m-1-i)>=N)]
        for i,j in L.bad: V=V[(V[:,i]==0)|(V[:,j]==0)]
        if L39:                                                              # Lemma 39: a spot with 5 points and another one with >= 4 are impossible
            assert 2*s.E/2/min(x for x in L.D.values() if x>0)<=.3056        # (r1+r2)/L <= sin 17.8 deg
            V=V[~(((V==5).sum(1)>=1)&((V>=4).sum(1)>=2))]
        n=len(V); sats=[]
        while len(V):
            v=tuple(int(x) for x in V[0])
            if L.sat(v):
                sats.append(v)
                for g in L.G: V=V[(V!=np.array([v[i] for i in g])).any(1)]
                if len(sats)>=8: return False,n,sats,time.time()-t0
                continue
            w=list(v); ch=True
            while ch:
                ch=False
                for i in sorted(range(L.m),key=lambda i:-w[i]):
                    if w[i]>0:
                        w[i]-=1
                        if not L.sat(tuple(w)): ch=True
                        else: w[i]+=1
            for g in L.G:
                c=np.array([w[i] for i in g]); L.core.append(tuple(c)); V=V[(V<c).any(1)]
            if time.time()-t0>lim: return None,n,sats,time.time()-t0
        return not sats,n,sats,time.time()-t0
if __name__=='__main__':  # PATTERNS N SECONDS RADIUS
    rad=float(sys.argv[4]) if len(sys.argv)>4 else .015; s.E=2*rad
    ok=True
    for nm in sys.argv[1].split(','):
        L=Lem(PAT[nm]); N=int(sys.argv[2]); lim=float(sys.argv[3])
        r=L.run(N,lim); print(nm,'radius',rad,'N',N,{True:'PROVED (all UNSAT)',False:'SAT',None:'TIME'}[r[0]],'| spots',L.m,'levels',[round(x,4) for x in L.lev],'classes',max(L.M.values())+1,'tol %.3f'%s.TOL,'vectors',r[1],'solver calls',L.calls,'unknown',L.unk,'minimal',len(set(L.core)),'sat',r[2][:3],'%.0f s'%r[3],flush=True); ok=ok and r[0] is True
    sys.exit(0 if ok else 1)
