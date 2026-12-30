# Second, exact and separately written treatment of the 107 sets of integers that sets.cpp settles by classes: places and common curves with rational numbers, and the largest set of pairwise
# compatible places by an exact clique search (or, where the search is cut off, a colouring). Compares with sets.log. For two places the squared distance is rational or different from all others.
import itertools as I,sys,re
GOAL=139
from fractions import Fraction as F
from math import isqrt
def root(a):
    n,d=a.numerator,a.denominator; r,s=isqrt(n),isqrt(d); return F(r,s) if r*r==n and s*s==d else None
def curves(R):
    c={('L',F(a+b,2)) for a,b in I.combinations(R,2)}
    for a in R:
        for u,v in I.combinations(R,2): c.add(('C',F(a),F(u-v)**2))
    return c
def meet(c,e):
    if c[0]=='L': c,e=e,c
    if c[0]=='L': return None
    if e[0]=='L': x=e[1]
    else:
        if c[1]==e[1]: return None
        x=(e[1]**2-c[1]**2+c[2]-e[2])/(2*(e[1]-c[1]))
    h=c[2]-(x-c[1])**2; return (x,h) if h>0 else None
def on(p,c): return p[0]==c[1] if c[0]=='L' else (p[0]-c[1])**2+p[1]==c[2]
def setup(P):
    C=[curves(R) for R in I.combinations(P,4) if len({abs(a-b) for a,b in I.combinations(R,2)})==6]; com=set.intersection(*C); pl=set()
    for c in C[0]-com:
        for e in next(D for D in C if c not in D):
            p=meet(c,e)
            if p and p not in pl and all(any(on(p,x) for x in D) for D in C): pl.add(p)
    return com,sorted(pl)
def graph(P,pl):
    n=len(pl); T=[]
    for t in I.combinations(range(6),3):
        s={F(P[a]-P[b])**2 for a,b in I.combinations(t,2)}
        if len(s)==3: T.append((t,s))
    d=[[(p[0]-a)**2+p[1] for a in P] for p in pl]; g=[[(s|{d[i][a] for a in t}) if len(s|{d[i][a] for a in t})==6 else None for t,s in T] for i in range(n)]; adj=[0]*(2*n)
    for i in range(n):
        for j in range(i):
            z=[u for u in (g[i][k]|{d[j][a] for a in t} for k,(t,s) in enumerate(T) if g[i][k] and g[j][k]) if len(u)==9]; r=root(pl[i][1]*pl[j][1]); b=(pl[i][0]-pl[j][0])**2+pl[i][1]+pl[j][1]
            for side in(0,1):
                if (not z) if r is None else all(b+(2*r if side else -2*r) in u for u in z):
                    for a in(0,1): x,y=2*i+a,2*j+(a^side); adj[x]|=1<<y; adj[y]|=1<<x
    for i in range(n): adj[2*i]|=1<<(2*i+1); adj[2*i+1]|=1<<(2*i)
    return adj
def clique(adj,limit=20000):      # (size, True) or (number of colours, False) if the search is cut off
    best=nodes=0; first=[0]
    def go(size,cand):
        nonlocal best,nodes
        nodes+=1; order=[]; rest=cand; c=0
        while rest:
            c+=1; q=rest
            while q: v=(q&-q).bit_length()-1; q&=~adj[v]&~(1<<v); rest&=~(1<<v); order.append((v,c))
        if size==0: first[0]=c
        for v,c in reversed(order):
            if size+c<=best or nodes>limit: return
            n=cand&adj[v]
            if n: go(size+1,n)
            else: best=max(best,size+1)
            cand&=~(1<<v)
    if adj: go(0,(1<<len(adj))-1)
    return (best,True) if nodes<=limit else (first[0],False)
if __name__=='__main__':
    top=n=exact=0
    for l in open('sets.log'):
        m=re.match(r'([\d,]+) common curves hold (\d+), places (\d+), bound (\d+)$',l)
        if not m: continue
        P=list(map(int,m.group(1).split(','))); com,pl=setup(P); caps=sum(6 if c[0]=='L' else 20 for c in com); w,ex=clique(graph(P,pl)); b=6+caps+w; n+=1; exact+=ex; top=max(top,b)
        if caps!=int(m.group(2)) or 2*len(pl)!=int(m.group(3)) or b>GOAL or (ex and b>int(m.group(4))): print('NOT CLOSED:',l,caps,len(pl),b); sys.exit(1)
    print('sets',n,', exact clique searches',exact,', largest bound',top)
    if n!=107 or exact<1: sys.exit('NOT CLOSED: number of sets')
    print('CLOSED: the same places and common curves, |S| <=',top)
