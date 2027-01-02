# Exact check of the certificates of five-122.md, Section 4, with integer polynomials (python-flint).
# usage: check_certificates.py     reads patterns.txt and certificates.jsonl.xz; last line "ALL OK" and exit code 0 only if every pattern and every order is covered
import sys,os,json,lzma,itertools as it,time
import flint
from order_sat import PAT,parse
DIR=os.path.dirname(os.path.abspath(__file__))
HAND_ALL={6,43}                                     # patterns treated by hand in the text
HAND={4:{(0,4,1,2,3),(0,4,1,3,2),(2,3,1,0,4)},34:{(2,4,0,1,3)}}   # single angular orders treated by hand in the text
R={}
for l in lzma.open(os.path.join(DIR,'certificates.jsonl.xz'),'rt'):
    d=json.loads(l);R[d['pattern'],tuple(d['order']),d['case']]=[((e,tuple(m)),int(c)) for e,m,c in d['terms']]
assert len(PAT)==16
bad=0;tot=0;t=time.time()
for z in sorted(PAT):
    E=parse(PAT[z]);n=max(max(a+b) for a,b in E)
    if z in HAND_ALL: print(z,'hand');continue
    cx=flint.fmpz_mpoly_ctx.get(['r%d'%i for i in range(n)]+['s%d'%i for i in range(1,n)],'lex');G=cx.gens();N=2*n-1
    cnt=0;hand=0;maxd=0
    for sig in it.permutations(range(n)):
        if sig[0]>sig[-1]: continue
        if sig in HAND.get(z,()): hand+=1;continue
        t0=cx.constant(0);P=[None]*n
        for p,i in enumerate(sig):                  # vector i = (r_i, r_i*tan), tangents increase along sig, first one is 0
            if p: t0=t0+G[n+p-1]
            P[i]=(G[i],G[i]*t0)
        pts=[(cx.constant(0),cx.constant(0))]
        for x,y in P: pts.append((pts[-1][0]+x,pts[-1][1]+y))
        d=lambda a,b:(pts[b][0]-pts[a][0])**2+(pts[b][1]-pts[a][1])**2
        Q=[d(*a)-d(*b) for a,b in E]
        cr=lambda i,j:P[i][0]*P[j][1]-P[j][0]*P[i][1]
        cases=[('',None)] if z!=39 else [('M',cr(0,2)-cr(1,3)),('N',cr(0,2)+cr(1,3)+2*cr(1,2))]
        for name,X in cases:
            tot+=1;q=Q+([X] if X is not None else [])
            if z==39 and X==0: q=Q
            H=[{} for _ in q]
            ent=R.get((z,sig,name))
            if ent is None: bad+=1;print('MISSING',z,sig,name);continue
            for (e,m),c in ent: H[e][m]=H[e].get(m,0)+c; maxd=max(maxd,len(str(abs(c))))
            S=cx.constant(0)
            for h,w in zip(H,q):
                if h: S=S+cx.from_dict(h)*w
            D=S.to_dict()
            ok=D and all(int(c)>=0 for c in D.values()) and any(int(c)>0 and not any(m[n:]) for m,c in D.items())
            if ok: cnt+=1
            else: bad+=1;print('BAD',z,sig,name)
    print(z,PAT[z],'certificates ok',cnt,'hand orders',hand,'longest integer',maxd,flush=True)
print('TOTAL',tot,'bad',bad,'ALL OK' if not bad else 'FAIL','%.0fs'%(time.time()-t))
sys.exit(bool(bad) or tot!=848)
