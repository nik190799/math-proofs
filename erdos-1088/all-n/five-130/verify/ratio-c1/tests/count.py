#!/usr/bin/env python3
# count.py DUMP z.txt [D] (D: damaged test, all bounds of the program and CAP lowered by D): second count, independent of groupr.h. For every graph written by tests/dump.h:
#  LOW : a large set of pairwise joined places (random greedy + exchange) in which each line holds at most 6 points (x=0: 5) and each circle 20 minus the points of A on it;
#        v, A, the line x=0, the mirror image of v and the open far parts of lines are added. The bound of the program must be >= LOW.
#  UP  : own upper bound: lines paid with min(6, colours + (6 if the far part is open)), everything else coloured greedily (largest degree first).
import sys,random,math
rnd=random.Random(5)
def run(f):
    nb=0;bad=0;rows=[]
    L=iter(open(f).read().split('\n'))
    for h in L:
        if not h.startswith('V '): continue
        _,r,cr,a,b,cap,n=h.split();r=int(r)-DD;cr=int(cr);b=float(b);a=float(a);cap=int(float(cap))-DD;n=int(n)
        cur=[tuple(map(int,x.split())) for x in next(L).split(';')]
        P=[-1,0]; A=None
        it=[];adj=[]
        for i in range(n):
            c,sg,x,y,wt,fr,hx,tu,td=next(L).split();it.append((int(c),int(sg),float(x),float(y),int(wt),int(fr),int(tu),int(td)))
            adj.append(int(hx[::-1],16))
        rows.append((r,cr,a,b,cap,cur,it,adj))
    return rows
def pts(s): # order of the points of A as in z.txt (doubled: 0, 2-2s, ...), taken from special.cpp: e.c[i]+s*e.d[i]
    return [e[0]+s*e[1] for e in E]
E=None
DD=int(sys.argv[3]) if len(sys.argv)>3 else 0
def main(f):
    global E
    w=open(sys.argv[2]).read().split()
    rows=run(f);E=[(2*float(x),2*float(y)) for x,y in zip(w[1::3],w[2::3])]
    bad=0;st=[]
    for r,cr,a,b,cap,cur,it,adj in rows:
        n=len(it);pa=pts(b);mem=[[] for _ in it];caps=[]
        for c,(t,i,j,k,tail) in enumerate(cur):
            if t==0:
                x0=(pa[i]+pa[j])/2;caps.append(6-sum(abs(p-x0)<1e-14 for p in pa))
            else:
                R=abs(pa[j]-pa[k]);caps.append(20-sum(abs(abs(p-pa[i])-R)<1e-14 for p in pa))
            for q,z in enumerate(it):
                if z[0]==c: mem[q].append(c)
                elif z[0]<0:
                    if t==0 and abs(z[2]-x0)<1e-13: mem[q].append(c)
                    elif t==1 and abs((z[2]-pa[i])**2+z[3]**2-R*R)<1e-12: mem[q].append(c)
        zero=[c for c,q in enumerate(cur) if q[0]==0 and caps[c]==5]; assert len(zero)==1
        tails=[c for c,q in enumerate(cur) if q[0]==0 and q[4] and c not in zero]
        base=5+5+1+cr
        dead=set(zero)
        # LOW: a set of places that are joined in pairs, together with far points of some open lines; such a far point lies on one side and is compatible with all places of the set; at most cur[c][4]>>2 on line c
        best=0
        for tr in range(90):
            c_=dict();P=(1<<n)-1;k=0;use=[]
            if tails and tr%3: use=rnd.sample(tails,rnd.randint(1,len(tails)) if tr%3==1 else 1)
            for q in range(n):
                if set(mem[q])&dead: P&=~(1<<q)
            for c in use:
                sd=rnd.choice([x for x in (0,1) if cur[c][4]>>x&1]);mc=min(caps[c],cur[c][4]>>2);k+=mc;c_[c]=mc
                for q in range(n):
                    if not it[q][6+sd]>>c&1: P&=~(1<<q)
            while P:
                cand=[q for q in range(n) if P>>q&1]
                s=rnd.sample(cand,min(len(cand),3+tr%12));q=max(s,key=lambda q:bin(adj[q]&P).count('1'))
                if any(c_.get(c,0)>=caps[c] for c in mem[q]): P&=~(1<<q);continue
                for c in mem[q]:c_[c]=c_.get(c,0)+1
                k+=1;P&=adj[q];P&=~(1<<q)
            best=max(best,k)
        low=base+best
        # own upper bound
        def col(S):
            S=sorted(S,key=lambda q:-bin(adj[q]).count('1'));cl=[];s=0
            for q in S:
                if it[q][5]: return 999
                for K in cl:
                    if not(adj[q]&K[0]): K[0]|=1<<q;K[1]=max(K[1],it[q][4]);break
                else: cl.append([1<<q,it[q][4]])
            return sum(k[1] for k in cl)
        left=set(range(n));up=base
        for c,q in enumerate(cur):
            if q[0]==0:
                S=[x for x in left if c in mem[x]]
                left-=set(S)
                if c in zero: continue
                up+=6 if c in tails else min(6,col(S))
        # circles that hold many colours: paid with their cap, greedily
        while True:
            u=col(left);g=[(col([x for x in left if c in mem[x]])-caps[c],c) for c,q in enumerate(cur) if q[0]==1]
            g=max(g)
            S=[x for x in left if g[1] in mem[x]];u2=caps[g[1]]+col(left-set(S))
            if u2<u: up+=caps[g[1]];left-=set(S)
            else: up+=u;break
        ok=cap>=low or r>cap   # a value above CAP is no bound: the program stops counting there (colr in groupr.h returns goal+1)
        bad+=not ok;st.append((r,low,up));print('bound %4d  LOW %3d  UP %3d  places %4d lines open %d %s'%(r,low,up,n,len(tails),'' if ok else 'WRONG'))
    print('COUNT: %d places v, wrong %d, LOW<=%d, UP<=CAP in %d, program <=CAP in %d'%(len(st),bad,max(s[1] for s in st),sum(s[2]<=rows[0][4] for s in st),sum(s[0]<=rows[0][4] for s in st)))
    sys.exit(bad>0)
main(sys.argv[1])
