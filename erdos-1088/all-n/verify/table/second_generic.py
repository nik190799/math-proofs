# second program, generic x: python3 second_generic.py n N < output of second_line.  For each K in a line GEN: the points of Y are common labels alpha*x+beta of all good (n-2)-sets B of K (B+x is good for x not special).
# Prints lines "X x K" (scaled to integers) for all x at which two differences of points of K+x+labels coincide; second_line treats these x. For all other x a formal search decides; it must find nothing.
import sys
from itertools import combinations as Co
from fractions import Fraction as F
n,N=int(sys.argv[1]),int(sys.argv[2]); H=n-1
def nd(p,q): d=(p[0]-q[0],p[1]-q[1]); return max(d,(-d[0],-d[1]))
def goodsets(S,k,first):                # good k-sets that contain first
    o=[]
    def go(c,ds,i):
        if len(c)==k: o.append(tuple(c)); return
        for j in range(i,len(S)):
            e=[nd(S[j],q) for q in c]
            if len(set(e))==len(e) and not ds&set(e): go(c+[S[j]],ds|set(e),j+1)
    go([first] if first else [],set(),0); return o
def ok(S,y):                            # S+y contains no formally good n-set with y
    def go(c,ds,i):
        if len(c)==n: return True
        for j in range(i,len(S)):
            e=[nd(S[j],q) for q in c]
            if len(set(e))==len(e) and not ds&set(e) and go(c+[S[j]],ds|set(e),j+1): return True
        return False
    return not go([y],set(),0)
nK=nx=0;big=0
for l in sys.stdin:
    if not l.startswith('GEN'): continue
    K=list(map(int,l.split()[1:])); nK+=1; M=max(K); G=goodsets([(0,a) for a in K],H-1,None); lab=None
    for B in G:
        b=[x[1] for x in B]; D={abs(u-v) for u,v in Co(b,2)}; s={(1,d) for d in D}|{(2,-c) for c in b}|{(0,a+d) for a in b for d in D if a+d>M}; lab=s if lab is None else lab&s
    lab=sorted(lab); Q=[(0,a) for a in K]+[(1,0)]; need=N-len(Q)
    ds=sorted({nd(p,q) for p,q in Co(Q+lab,2)}); X=set()
    for (a,b),(c,d) in Co(ds,2):
        for s in (1,-1):                 # a x + b = s (c x + d)
            if a!=s*c:
                x=F(s*d-b,a-s*c)
                if x>M: X.add(x)
    for a,b in ds:
        if a and F(-b,a)>M: X.add(F(-b,a))
    for x in sorted(X): q=x.denominator; print('X',x.numerator,*(q*a for a in K)); nx+=1
    def dfs(S,i):
        global big
        big=max(big,len(S))
        if len(S)==N: print("FORMAL FAMILY",S); sys.exit(1)
        for j in range(i,len(lab)):
            if N-len(S)>len(lab)-j: return
            if ok(S,lab[j]): dfs(S+[lab[j]],j+1)
    dfs(Q,0)
sys.stderr.write("K %d special x %d largest formal set %d of %d\n"%(nK,nx,big,N))
