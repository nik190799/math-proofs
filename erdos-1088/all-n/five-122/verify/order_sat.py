# Section 5 of five-122.md: is there a "distance order" on the intervals of m chain points with a tie in every 5-subset and none of the 16 patterns?
# usage: order_sat.py ENC M SOLVER [PROOF]     ENC A or B (two encodings with different variables), M points; with PROOF the files PROOF.cnf and PROOF.drat are written
import os,sys,time,itertools as it
def parse(s): return [((int(w[0]),int(w[1])),(int(w[3]),int(w[4]))) for w in s.split()]
PAT={int(l.split(':')[0]):l.split(':')[1].strip() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'patterns.txt')) if l.strip()}
def patterns():
    out=[]
    for z in sorted(PAT):
        E=[tuple(sorted(p)) for p in parse(PAT[z])];k=1+max(b for p in E for a,b in p)
        R=[tuple(sorted(((k-1-b,k-1-a),(k-1-d,k-1-c)))) for (a,b),(c,d) in E]
        for X in {tuple(sorted(E)),tuple(sorted(R))}: out.append((z,k,X))
    return out
def encA(m,lem=True,n=5):
    """three variables per pair of intervals: a<b, b<a, a=b"""
    I=list(it.combinations(range(m),2));C=[];c=0;lt={};eq={}
    for a,b in it.combinations(I,2):
        x,y,e=c+1,c+2,c+3;c+=3;lt[a,b]=x;lt[b,a]=y;eq[a,b]=eq[b,a]=e
        C+=[[x,y,e],[-x,-y],[-x,-e],[-y,-e]]
        if b[0]<=a[0] and a[1]<=b[1]: C.append([x])
        if a[0]<=b[0] and b[1]<=a[1]: C.append([y])
    for a,b,d in it.permutations(I,3): C.append([-lt[a,b],lt[a,d],lt[d,b]])
    for s in it.combinations(range(m),n): C.append([eq[p] for p in it.combinations(list(it.combinations(s,2)),2)])
    if lem:
        for z,k,X in patterns():
            for s in it.combinations(range(m),k): C.append([-eq[(s[a],s[b]),(s[u],s[v])] for (a,b),(u,v) in X])
    val=lambda D:{**{lt[a,b]:D[a]<D[b] for a,b in lt},**{eq[a,b]:D[a]==D[b] for a,b in eq}}
    return C,c,val
def encB(m,lem=True,n=5):
    """one variable G(a,b) 'd(a)>=d(b)' per ORDERED pair; nested pairs are constants; ties are switched on only by a selector per tie (one direction)"""
    iv=[(j-w,j) for w in range(1,m) for j in range(w,m)];num={};C=[];c=0
    inside=lambda a,b:a!=b and b[0]<=a[0] and a[1]<=b[1]
    for a in iv:
        for b in iv:
            if a!=b and not inside(a,b) and not inside(b,a): c+=1;num[a,b]=c
    G=lambda a,b:True if inside(b,a) else False if inside(a,b) else num[a,b]
    def put(L):           # L: list of (truth value or variable, sign)
        o=[]
        for v,s in L:
            if v is True or v is False:
                if v==s: return
            else:o.append(v if s else -v)
        C.append(o)
    for a,b in num:
        if a<b: C.append([num[a,b],num[b,a]])
    for a,b,d in it.permutations(iv,3): put([(G(a,b),False),(G(b,d),False),(G(a,d),True)])
    sel={}
    for a,b in num:
        if a<b: c+=1;sel[a,b]=c;C+=[[-c,num[a,b]],[-c,num[b,a]]]
    for s in it.combinations(range(m),n):
        J=sorted(it.combinations(s,2));C.append([sel[a,b] for a,b in it.combinations(J,2) if (a,b) in sel])
    if lem:
        for z,k,X in patterns():
            for s in it.combinations(range(m),k):
                L=[]
                for (a,b),(u,v) in X: p,q=(s[a],s[b]),(s[u],s[v]);L+=[(G(p,q),False),(G(q,p),False)]
                put(L)
    val=lambda D:{**{v:D[a]>=D[b] for (a,b),v in num.items()},**{v:D[a]==D[b] for (a,b),v in sel.items()}}
    return C,c,val
if __name__=="__main__":
    from pysat.solvers import Solver
    e,m,sv=sys.argv[1],int(sys.argv[2]),sys.argv[3]
    C,nv,val=(encA if e=='A' else encB)(m);t=time.time();pf=sys.argv[4] if len(sys.argv)>4 else None
    S=Solver(name=sv,bootstrap_with=C,with_proof=bool(pf));r=S.solve()
    print('enc',e,'m',m,sv,'vars',nv,'clauses',len(C),'->','SAT' if r else 'UNSAT','%.1fs'%(time.time()-t),flush=True)
    if pf and not r:
        open(pf+'.cnf','w').write('p cnf %d %d\n'%(nv,len(C))+''.join(' '.join(map(str,x))+' 0\n' for x in C))
        P=S.get_proof();open(pf+'.drat','w').write('\n'.join(P)+'\n');print('proof lines',len(P))
