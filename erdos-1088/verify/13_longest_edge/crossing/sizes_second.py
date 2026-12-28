# sizes_second.py: the possible sizes of Claim C17 computed a second time: labelled points of M, E, F are distributed to X_c, X_d or neither; compared with cross.py for all cases that occur in the cover.
import itertools as I, random, functools, sys, cross
@functools.lru_cache(None)
def mine(row,k,fc,fd,star):
    s,m,e,f=row; e-=k; res=set()
    if star and f==4: return frozenset()
    F=['p']+['q']*(f-1) if star else ['q']*f
    cols=[]
    for a in I.product('cd-',repeat=m):
        if a!=tuple(sorted(a)): continue
        for b in I.product('cd-',repeat=e):
            if b!=tuple(sorted(b)): continue
            for g in I.product('cd-',repeat=f):
                ok=True; size={}
                for w,fl in (('c',fc),('d',fd)):
                    M,E=a.count(w),b.count(w); G=[t for t,z in zip(F,g) if z==w]
                    if M and not fl&1: ok=False
                    if E and not fl&2: ok=False
                    if G and not star and f==3 and not fl&4: ok=False
                    if G and not star and f==4 and not fl&8: ok=False
                    if star and 'p' in G and 'q' in G: ok=False     # |pq|=1, near sets have diameter <=2rho
                    n=M+E+len(G); size[w]=n
                    if not 1<=n<=5: ok=False
                    if not((M and fl&16) or (E and fl&32) or G): ok=False
                    # D3 with the whole cluster / all q's (diameter<=dl) added
                    if G and (not star or 'q' in G):
                        if n+sum(1 for t,z in zip(F,g) if t=='q' and z!=w)>5: ok=False
                if not star and 'c' in g and 'd' in g: ok=False        # a cluster cannot meet both (|cd|=1)
                if ok: res.add((size['c'],size['d']))
    return frozenset(res)
def L39(p,q): return max(p,q)==5 and min(p,q)>=4
def myfeas(fa,fb,fc,fd,ap,thin):
    out=set()
    for R in cross.ROWS:
        for Q in cross.ROWS:
            for k in range(R[2]+1):
                for l in range(Q[2]+1):
                    CD=[z for w in(False,True) for z in mine(R,k,fc,fd,w) if z[0]+z[1]==Q[0]+l]; AB=[z for w in(False,True) for z in mine(Q,l,fa,fb,w) if z[0]+z[1]==R[0]+k]
                    for c,d in CD:
                        for a,b in AB:
                            if a+b+c+d>15 or L39(a,b) or L39(c,d): continue
                            D=[(a,c,b+d),(a,d,b+c),(b,c,a+d),(b,d,a+c)]; ok=True
                            for i,(p,q,K) in enumerate(D):
                                if ap>>i&1 and L39(p,q): ok=False
                                if thin>>i&1:
                                    cap=5 if K>=9 else 6 if K>=7 else 7 if K>=1 else 9
                                    if p+q>cap: ok=False
                                if thin>>(i+4)&1 and p+q>5: ok=False
                            if ok: out.add((a,b,c,d))
    return out
import numpy as np
cross.MODES=((0,1),(0,1)); miss=0; keys=set(); orig=cross.feas
def spy(*k): keys.add(k); return orig(*k)
cross.feas=spy; cross.cover(4); keys=sorted(keys); print('flag keys met in the cover',len(keys))
FP=sorted({(k[0],k[1]) for k in keys}|{(k[2],k[3]) for k in keys}); print('flag pairs',len(FP),flush=True)
bad=n=0
for row in cross.ROWS:
    for k in range(row[2]+1):
        for star in (False,True):
            for fc,fd in FP:
                A=mine(row,k,fc,fd,star); B=frozenset() if star and row[3]==4 else cross.side(row,k,fc,fd,star); n+=1
                if A-B:
                    bad+=1
                    if bad<5: print('MISSING in cross',row,k,fc,fd,star,A-B)
print('side compared',n,'missing in cross.py',bad,flush=True)
diff=0
for k in keys:
    A=myfeas(*k); B=orig(*k); miss+=not A<=B; diff+=(A!=B)
    if bool(A)!=bool(B): print('verdict differs',k,len(A),len(B)) if diff<6 else 0
print('keys where cross.py is too strong',miss,'different',diff); print('RESULT','ok' if not bad and not miss else 'WRONG'); sys.exit(bool(bad or miss))
