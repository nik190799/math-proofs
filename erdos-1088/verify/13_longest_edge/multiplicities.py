# integer check of the hand cases: max over all multiplicity patterns of  6k + (LL points) - sum C(mu,2)   (R=7) with SL,LL pairs spread evenly
C=lambda m:m*(m-1)//2
def even(n,b): q,r=divmod(n,b) if b else (0,0); return None if (b==0 and n) else (b-r)*C(q)+r*C(q+1)
import itertools
for k in range(8):
    L=7-k;best=None;bn=None
    pats=[()] if k<2 else []
    if k>=2: # star centre + leaves, or triangle
        for l in range(1,k): pats+= [('star',)+m for m in itertools.product(range(0,7),repeat=l) if sum(m)<=6]
        if k>=3: pats+=[('tri',)+m for m in itertools.product(range(0,7),repeat=3) if m[0]+m[1]<=6 and m[0]+m[2]<=6 and m[1]+m[2]<=6]
    for pt in pats:
        m=pt[1:];w=sum(m);deg=[0]*k
        if pt and pt[0]=='star':
            for i,v in enumerate(m): deg[0]+=v;deg[i+1]+=v
        elif pt: deg[0]=m[0]+m[1];deg[1]=m[0]+m[2];deg[2]=m[1]+m[2]
        LL=21-6*k+w
        if LL<0: continue
        pen=sum(map(C,m));e=[even(6-x,L) for x in deg]
        if None in e: continue
        pen+=sum(e); x=even(LL,C(L)) 
        if x is None: continue
        pen+=x
        chain=2*(L if L%2==0 else L-1)
        v=6*k+min(LL,chain)-pen
        best=v if best is None else max(best,v); u=6*k-pen; bn=u if bn is None else max(bn,u)
    print('k',k,'active max',best,'(need 22)  no active max',bn,'(need 21)')
