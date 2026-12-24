"""Tests for proof-cycles-even-colours.md, in exact arithmetic. Standard library only.

On coloured complete graphs: the bound for one component and the sum of the gains (Lemma 1), Lemma 2, Lemma 5.
Then the values of delta_k. These are tests, not a part of the proof. Exit code 0 if all checks pass.

    python3 cycles_even_colours.py             run all checks
    python3 cycles_even_colours.py --faults    every planted fault must be caught
"""
import random, sys

FAULT = None


def need(ok, what):
    if not ok:
        print('CHECK FAILED:', what)
        sys.exit(1)


from fractions import Fraction as F
from collections import defaultdict,deque
def cover(V,adj):
    # half-integral min cover through Koenig on the double cover
    mr={}
    def aug(u,seen):
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                if v not in mr or aug(mr[v],seen): mr[v]=u; return True
        return False
    for u in V: aug(u,set())
    ml={u:v for v,u in mr.items()}
    Z=set(u for u in V if u not in ml); R=set(); st=list(Z)
    while st:
        u=st.pop()
        for v in adj[u]:
            if v not in R:
                R.add(v); w=mr[v]
                if w not in Z: Z.add(w); st.append(w)
    return {v:F((v not in Z)+(v in R),2) for v in V}
def check(n,s,col):
    comps=[]  # (colour, V, adj, cover, sum)
    for g in range(s):
        adj={v:[u for u in range(n) if u!=v and col(u,v)==g] for v in range(n)}
        seen=set()
        for v in range(n):
            if v in seen: continue
            C=[v]; seen.add(v)
            for x in C:
                for y in adj[x]:
                    if y not in seen: seen.add(y); C.append(y)
            comps.append((g,C,adj,cover(C,adj)))
    nu=max(1,max(sum(c[3].values()) for c in comps)); d=1/(2*nu); w=n*d
    ep=s-(F(1,2) if FAULT!='gain' else 1)-w+d
    val=[{} for _ in range(n)]; l=[{} for _ in range(n)]; K=[{} for _ in range(n)]
    for i,(g,C,adj,c) in enumerate(comps):
        if len(C)<=2*nu: c={v:F(1,2) for v in C}
        e=sum(len(adj[v]) for v in C)/F(2); f=0
        for v in C:
            val[v][g]=c[v]; K[v][g]=i; D=len(adj[v])
            if c[v]==1: l[v][g]=(len(C)-D)*d; f+=(nu/F(2) if FAULT!='hub' else nu)+F(len(C)-D,2)
            elif c[v]==F(1,2): l[v][g]=1-D*d; f+=nu-F(D,2)
        need(e<=nu*len(C)-f, 'Lemma 1, one component')
    tot=0;S0=Bal=0
    cls=defaultdict(list)
    for v in range(n):
        h=sum(x==1 for x in val[v].values()); z=sum(x==0 for x in val[v].values()); L=sum(l[v].values())
        tot+=F(1,2)+ep-F(h,2)-L
        if h==1 and z==s-1: S0+=1
        if h==z==0: Bal+=1
        gs=sorted(l[v])
        for a in gs:
            for b in gs:
                if a<b: cls[K[v][a],K[v][b],a,b].append(v)
    need(tot>=0, 'Lemma 1, sum of gains')
    for (_,_,a,b),S in cls.items():
        for x in S: need(len(S)*d<=l[x][a]+l[x][b]-(d if FAULT!='pair' else 4*d), 'Lemma 2')
    need((S0+Bal)*d<=(F(s*s,s+1) if FAULT!='balanced' else F(s*s,s+2)), 'Lemma 5')
    return w,S0,Bal,n

def main():
    rnd=random.Random(1)
    def constr(s,m):
        N=2*(s-1)*m
        def col(u,v):
            if u>v:u,v=v,u
            i,j=u//(2*m),v//(2*m); a,b=(u//m)%2,(v//m)%2
            if i==j: return s-1
            if a==b: return min(i,j)   # A-A,B-B colour i<i'
            return max(i,j)
        return N,col
    for s in (3,4): print('2(s-1)',s,check(*(lambda N,c:(N,s,c))(*constr(s,5))))
    def ag3(m):
        def col(u,v):
            a,b=u//m,v//m; x,y=(a%3-b%3)%3,(a//3-b//3)%3
            if (x,y)==(0,0): return 0
            if x==0: return 0
            return 1+(y*x)%3
        return 9*m,col
    N,c=ag3(3);print('AG(2,3)',check(N,4,c))
    print('s=2',check(29,2,lambda u,v:0 if max(u,v)<19 else 1))
    cnt=0;best={}
    for it in range(3000):
        s=rnd.choice((3,4)); b=rnd.randint(2,8); sz=[rnd.randint(1,4) for _ in range(b)]
        own=[i for i in range(b) for _ in range(sz[i])]
        bias=[rnd.randrange(s) for _ in range(b)]; T={}
        for i in range(b):
            for j in range(i,b): T[i,j]=rnd.choice((rnd.randrange(s),bias[i]))
        noise=rnd.choice((0,0,.05,.3)); M={}
        n=len(own)
        for u in range(n):
            for v in range(u+1,n): M[u,v]=rnd.randrange(s) if rnd.random()<noise else T[own[u],own[v]]
        r=check(n,s,lambda u,v:M[min(u,v),max(u,v)]); cnt+=1
        k=(s,r[1]>0,r[2]>0); best[k]=max(best.get(k,0),float(r[0]))
    print(cnt,'random colourings ok',best)
    for s in range(3,13):
        m0=F(s-1,2*(s+1)); A=F(s*s*(s-1)**3*(2*s-3),2*(s-2)); e0=m0**2/(A+1)
        # largest e with (m0-e)^2 <= A e fails below e0
        need((m0-e0)**2>=A*e0 and e0<F(1,2*s) and 2*e0==F((s-1)**2,2*(s+1)**2)/(A+1) and 2*e0*4*s**5>=1, 'delta')
        if FAULT=='delta': need((m0-20*e0)**2>=A*20*e0, 'delta')
        print(s,A,2*e0,float(2*e0),float(2*e0*s**5))
    print('ALL CHECKS PASSED')


def faults():
    import os, subprocess
    bad = 0
    for f in ('pair', 'balanced', 'hub', 'gain', 'delta'):
        r = subprocess.run([sys.executable, '-I', os.path.abspath(__file__), '--fault', f], capture_output=True, text=True)
        ok = r.returncode == 1 and 'CHECK FAILED' in r.stdout
        bad += not ok
        print(f, 'caught' if ok else 'NOT CAUGHT', r.stdout.strip().split(chr(10))[-1] if ok else r.stderr[-300:])
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    if '--faults' in sys.argv:
        faults()
    if '--fault' in sys.argv:
        FAULT = sys.argv[sys.argv.index('--fault') + 1]
    main()
