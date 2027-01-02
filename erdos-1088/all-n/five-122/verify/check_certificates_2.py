# Second exact check of the certificates: plain Python integers, patterns read from the text, no code in common with check_certificates.py.
# usage: check_certificates_2.py
# v_a=r_a(1,T_a), T_a=prefix sum of s along the angular order.  v_a.v_b=r_a r_b(1+T_a T_b), v_a x v_b=r_a r_b(T_b-T_a), |ij|^2=sum of v_a.v_b.
import os,sys,json,lzma,random,itertools as it,time
from read_text import PAT
F=os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates.jsonl.xz')
def load(): return {(d['pattern'],tuple(d['order']),d['case']):[((e,tuple(m)),int(c)) for e,m,c in d['terms']] for d in map(json.loads,lzma.open(F,'rt'))}
HANDALL={6,43}; HAND={4:{(0,4,1,2,3),(0,4,1,3,2),(2,3,1,0,4)},34:{(2,4,0,1,3)}}
B=8   # bits per exponent; monomial = packed int, variables r0..r(n-1), s1..s(n-1)
def polys(n,sig,E,extra):
    pos={a:i for i,a in enumerate(sig)};r=lambda a:1<<(B*a);s=lambda j:1<<(B*(n-1+j))
    def dot(a,b):
        o={r(a)+r(b):1}
        for i in range(1,pos[a]+1):
            for j in range(1,pos[b]+1): k=r(a)+r(b)+s(i)+s(j);o[k]=o.get(k,0)+1
        return o
    def comb(L):
        o={}
        for c,p in L:
            for k,v in p.items(): o[k]=o.get(k,0)+c*v
        return {k:v for k,v in o.items() if v}
    sq=lambda I:comb([(1,dot(a,b)) for a in range(*I) for b in range(*I)])
    def cross(a,b):
        return comb([(1,{r(a)+r(b)+s(j):1 for j in range(1,pos[b]+1)}),(-1,{r(a)+r(b)+s(j):1 for j in range(1,pos[a]+1)})])
    Q=[comb([(1,sq(x)),(-1,sq(y))]) for x,y in E]
    if extra=='M': Q.append(comb([(1,cross(0,2)),(-1,cross(1,3))]))
    if extra=='N': Q.append(comb([(1,cross(0,2)),(1,cross(1,3)),(2,cross(1,2))]))
    return Q
def verify(n,Q,C):
    P={}
    for (e,m),c in C:
        if type(c) is not int or any(type(x) is not int or x<0 or x>50 for x in m) or len(m)!=2*n-1 or not 0<=e<len(Q): return False
        k=sum(x<<(B*i) for i,x in enumerate(m))
        for a,v in Q[e].items(): P[a+k]=P.get(a+k,0)+c*v
    low=(1<<(B*n))-1
    return all(v>=0 for v in P.values()) and any(v>0 and k<=low for k,v in P.items())
def table(R,verbose=1):
    used=0;bad=[]
    for z,E in sorted(PAT.items()):
        n=max(max(a+b) for a,b in E);ok=hand=0
        if z in HANDALL: continue
        seen=set()
        for sig in it.permutations(range(n)):
            if sig[::-1] in seen: continue     # mirror image of the plane
            seen.add(sig)
            s=min(sig,sig[::-1])
            if s in HAND.get(z,()): hand+=1;continue
            for x in (('M','N') if z==39 else ('',)):
                c=R.get((z,s,x))
                if c is None: bad.append(('missing',z,s,x));continue
                used+=1
                if verify(n,polys(n,s,E,x),c): ok+=1
                else: bad.append(('bad',z,s,x))
        if verbose: print(z,'steps',n,'orders',len(seen),'ok',ok,'hand',hand,flush=True)
    return used,bad
if __name__=="__main__":
    t=time.time();R=load();print('entries',len(R),'patterns',len(PAT))
    u,b=table(R);print('TOTAL used',u,'bad',len(b),b[:3],'%.0fs'%(time.time()-t))
    # the polynomials Q against real coordinates: test with random integers
    random.seed(1);w=0
    for z,E in PAT.items():
        n=max(max(a+b) for a,b in E)
        for _ in range(40):
            sig=tuple(random.sample(range(n),n));r=[random.randint(1,50) for _ in range(n)];s=[random.choice([0,random.randint(0,20)]) for _ in range(n-1)]
            T=[0]*n;h=0
            for i,a in enumerate(sig): h+=s[i-1] if i else 0;T[a]=h
            p=[(0,0)]
            for a in range(n): p.append((p[-1][0]+r[a],p[-1][1]+r[a]*T[a]))
            d=lambda I:(p[I[1]][0]-p[I[0]][0])**2+(p[I[1]][1]-p[I[0]][1])**2
            cr=lambda a,b:r[a]*r[b]*(T[b]-T[a]);val=r+s
            def ev(q):
                o=0
                for k,c in q.items():
                    for v in val: c*=v**(k&255);k>>=B
                    o+=c
                return o
            X='MN'[_%2] if z==39 else '';Q=polys(n,sig,E,X);W=[d(a)-d(b) for a,b in E]
            if X: W.append(cr(0,2)-cr(1,3) if X=='M' else cr(0,2)+cr(1,3)+2*cr(1,2))
            w+=[ev(q) for q in Q]!=W
    print('Q evaluated against coordinates: wrong',w)
    # the check must reject wrong input
    keys=sorted(R);det=n1=dr=0
    for key in random.sample(keys,150):
        z,s,x=key;E=PAT[z];n=len(s);Q=polys(n,s,E,x);C=R[key]
        i=random.randrange(len(C));K=list(C);K[i]=(K[i][0],-K[i][1]);n1+=1;det+=not verify(n,Q,K)
        e=random.choice(sorted({q[0][0] for q in C}));dr+=not verify(n,Q,[q for q in C if q[0][0]!=e])   # one used equality dropped
    print('one sign flipped: rejected',det,'of',n1,'; one used equality dropped: rejected',dr,'of',n1)
    z0=verify(5,polys(5,(0,1,2,3,4),PAT[12],''),[]);print('identically zero combination accepted?',z0)
    k=keys[333];R2=dict(R);del R2[k];mi=table(R2,0)[1];print('order deleted',k,'->',mi)
    ok=u==len(R)==848 and not b and not w and det>=140 and not z0 and len(mi)==1
    print('ALL OK' if ok else 'FAIL');sys.exit(not ok)
