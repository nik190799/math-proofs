# Test of the counting lemmas of Section 5.3 (Lemmas 16 to 19) on 27 sets with at most 30 points: all four-point subsets, all pairs, exact arithmetic
# (points in Z[zeta_12] or Z[zeta_5], squared distances as integer vectors). Prints how often each case occurred and fails if one of them never occurs.
import itertools as I, random, collections, sys
from fractions import Fraction as F
random.seed(8080)
class Ring:
    def __init__(s,n):
        s.n=n
        if n==12: s.z=lambda v:(-v[3],v[0],v[1]+v[3],v[2])
        else: s.z=lambda v:(-v[3],v[0]-v[3],v[1]-v[3],v[2]-v[3])
        s.Z=[(1,0,0,0)]
        for _ in range(n-1): s.Z.append(s.z(s.Z[-1]))
        assert s.z(s.Z[-1])==(1,0,0,0)
    def mul(s,u,v):
        r=[0]*4
        for x in u: r=[p+x*q for p,q in zip(r,v)]; v=s.z(v)
        return tuple(r)
    def conj(s,v): return tuple(sum(v[i]*s.Z[-i%s.n][j] for i in range(4)) for j in range(4))
sub=lambda u,v:tuple(a-b for a,b in zip(u,v)); add=lambda u,v:tuple(a+b for a,b in zip(u,v))
Ev=collections.Counter()
def study(name,R,P):
    P=sorted(set(P)); N=len(P); C=N*(N-1)//2; ids={}; D=[[-1]*N for _ in P]
    for a,b in I.combinations(range(N),2):
        w=sub(P[a],P[b]); D[a][b]=D[b][a]=ids.setdefault(R.mul(w,R.conj(w)),len(ids))
    def par(a,b,c,d):
        u,v=sub(P[a],P[b]),sub(P[c],P[d]); x=R.mul(u,R.conj(v)); return x==R.conj(x)      # real
    n=[collections.Counter(x for x in r if x>=0) for r in D]; e=collections.Counter(D[a][b] for a,b in I.combinations(range(N),2))
    T=sum(v*(v-1)//2 for r in n for v in r.values()); X=sum(v*(v-1)//2 for v in e.values())-T; W2=sum(v*v for r in n for v in r.values()); assert W2==2*T+2*C
    W3=sum(n[b][D[b][c]]*n[c][D[b][c]] for b in range(N) for c in range(N) if b!=c)
    tri=sum(D[a][b]==D[a][c]==D[b][c] for a,b,c in I.combinations(range(N),3))
    x_=Q=pp=K=sq=pe=0; pj=F(0)
    for f in I.combinations(range(N),4):
        a,b,c,d=f; al=[((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]; Ms=[m for m in al if D[m[0][0]][m[0][1]]==D[m[1][0]][m[1][1]]]
        t=0
        for (u,v),(w,z) in al:
            if D[u][w]==D[v][z] and D[u][z]==D[v][w]:
                if add(P[u],P[v])!=add(P[w],P[z]) or (par(u,v,u,w) and par(u,v,u,z)): t+=1
                else: Ev['two pairs exchanged by a half turn only']+=1
        if not Ms: assert t==0; Ev['no matching']+=1; continue
        iso=any(D[u][v]==D[u][w] or D[u][v]==D[v][w] or D[u][w]==D[v][w] for u,v,w in I.combinations(f,3))
        q=sum(any(D[u][v]==D[m[0][0]][m[0][1]] for u in m[0] for v in m[1]) for m in Ms)
        cnt=sorted(collections.Counter(D[u][v] for u,v in I.combinations(f,2)).values()); x=len(Ms)
        S=(cnt==[2,4] and x==3 and t==2); G=(x==2 and t==1 and q==2)
        if G: assert cnt==[3,3] and R.n==5; Ev['pentagon minus a vertex']+=1
        if S: assert q==2; Ev['square']+=1
        if t==2 and not S: assert x==3 and q==0; Ev['rectangle not square']+=1
        if x==2 and t==0 and cnt[-1]==5: Ev['60-degree rhombus']+=1
        elif x==2 and t==0 and cnt[-1]==4: Ev['other rhombus']+=1
        if t==1 and not G: Ev['trapezoid, iso triple=%s, collinear=%s'%(iso,par(a,b,c,d) and par(a,b,a,c))]+=1
        assert t<=2
        assert (0 if iso else 1)<=x-q-t+S+G,(f,x,q,t)
        x_+=x; Q+=not iso; pp+=q; K+=t; sq+=S; pe+=G
    assert x_==X and 2*sq<=C and pe<=2*C
    # group the pairs by their perpendicular bisector
    reps=[]
    for u,v in I.combinations(range(N),2):
        for r in reps:
            w,z=r[0]      # the same bisector: parallel, and u,v and w,z are exchanged together, but not by a half turn only
            if par(u,v,w,z) and D[u][w]==D[v][z] and D[u][z]==D[v][w] and (add(P[u],P[v])!=add(P[w],P[z]) or par(u,v,u,w)): r[1]+=1; break
        else: reps.append([(u,v),1])
    for r in reps:
        u,v=r[0]; r.append(sum(D[u][w]==D[v][w] for w in range(N) if w not in(u,v)))
    assert sum(k*(k-1)//2 for _,k,_ in reps)==K and sum(k*m for _,k,m in reps)==T
    Ev['mirror lines with 0 points, >=2 pairs']+=sum(k>1 and m==0 for _,k,m in reps); Ev['mirror lines with 1 point, >=2 pairs']+=sum(k>1 and m==1 for _,k,m in reps)
    lb=F(0)
    for b,c in I.combinations(range(N),2):
        s=D[b][c]; com=[a for a in range(N) if D[a][b]==s==D[a][c]]; t=len(com); x=n[b][s]-1; y=n[c][s]-1; pj_=F(0)
        for a in range(N):
            if a==c or D[a][b]!=s: continue
            for d in range(N):
                if d in(b,a) or D[c][d]!=s: continue
                pj_+=F(1,1+(D[a][c]==s)+(D[b][d]==s)+(D[a][d]==s))
        bd=x*y-F(x+y,4)-F(t*(x+y),2); assert pj_>=bd; pj+=pj_; lb+=bd; Ev['edge with %d common neighbours, n_b=1 or n_c=1: %s'%(t,min(x,y)==0)]+=1
    assert pj==pp; dg=max(max(r.values()) for r in n)
    assert lb>=F(W3,2)-F(5,4)*W2+F(3,2)*C-3*(dg-1)*tri
    al=T/C; mx=max(m for *_,m in reps); Y=sum((2*v/N)**2 for v in e.values())
    assert W3>=sum(N*(2*v/N)**3 for v in e.values())-1e-6 and Y<=W2/N+1e-6 and sum((2*v/N)**3 for v in e.values())>=Y*Y/(N-1)-1e-6
    kap=max(1.125*max(al-2,0)**2-1,0)/2; assert mx<=6 and K>=kap*C-1e-6; Ev['at most 6 points on every bisector']+=1
    if al+1<=N/8: bd=N*(al+1)/4-(al+1)**2+1.5*al+3-kap; assert Q<=bd*C+3*(dg-1)*tri+1e-6; Ev['whole bound for Q (alpha+1<=N/8)']+=1
    print(name,'N',N,'alpha %.2f max on bisector %d tri %d | /C: X %.2f V %.2f>=%.2f K %.2f>=%.2f Q* %.2f'%(al,mx,tri,X/C,pp/C,lb/C,K/C,kap,Q/C),flush=True)
if __name__=='__main__':
    R=Ring(12); Z=R.Z; O=(0,0,0,0)
    study('ring25',R,[O]+Z+[R.mul(z,sub(Z[1],Z[0])) for z in Z])
    grid=lambda A,B:[add(tuple(a*x for x in Z[0]),tuple(b*x for x in Z[3])) for a in A for b in B]
    study('grid 5x5',R,grid(range(5),range(5))); study('grid 6x5',R,grid(range(6),range(5)))
    study('line-rich {-3,-1,1,3}+..',R,grid([-3,-1,0,1,3],[-1,0,1]))
    V=[sub(Z[1],Z[0]),Z[0],Z[2],add(Z[0],Z[1]),add(Z[0],Z[3]),add(Z[0],Z[2]),sub(Z[0],Z[3])]
    def sym(R,rots,k,ref):
        S={O} if random.random()<.5 else set()
        while len(S)<k:
            v=tuple(random.randint(-1,1) for _ in range(4))
            for r in rots:
                S.add(R.mul(R.Z[r],v)); 
                if ref: S.add(R.mul(R.Z[r],R.conj(v)))
        return list(S)
    for j in range(14): study('sym12-%d'%j,R,sym(R,random.choice([(0,),(0,6),(0,3,6,9),(0,4,8),range(0,12,2),range(12)]),random.choice([12,18,24]),random.random()<.7))
    R5=Ring(5); g=R5.Z
    study('two pentagons+centre',R5,[O]+g+[tuple(-x for x in z) for z in g]); 
    for j in range(8): study('sym5-%d'%j,R5,sym(R5,random.choice([(0,),range(5)]),random.choice([12,18,24]),random.random()<.7))
    print(); [print('%8d  %s'%(v,k)) for k,v in sorted(Ev.items())]
    CASES=['square','rectangle not square','60-degree rhombus','other rhombus','pentagon minus a vertex','no matching','two pairs exchanged by a half turn only','mirror lines with 0 points, >=2 pairs',
      'mirror lines with 1 point, >=2 pairs','at most 6 points on every bisector','whole bound for Q (alpha+1<=N/8)']+['trapezoid, iso triple=%s, collinear=%s'%(a,b) for a in(True,False) for b in(True,False)]
    CASES+=['edge with %d common neighbours, n_b=1 or n_c=1: %s'%x for x in((0,True),(0,False),(1,False),(2,False))]
    if set(CASES)!=set(Ev) or min(Ev.values())<=0: sys.exit('NOT CLOSED: a case never occurred')
    print('CLOSED: no failure, all',len(CASES),'cases occurred')
