# plant.py TAB OUT kind : raise one stored order by 1 (kind f: an entry of the pair table with k>=1 ; f0: an entry with k=0 ; t: third-circle table; d: discriminant)
import numpy as np,sys
TAB,OUT,kind=sys.argv[1:4]; seed=int(sys.argv[4]) if len(sys.argv)>4 else 0
b=np.fromfile(TAB,np.int8).copy(); p=0; rng=np.random.default_rng(seed)
for E in 'LT':
    n=int(b[p:p+4].copy().view(np.int32)[0]); p+=4
    if n==0: continue
    offs={}
    for nm,m in (('d',n),('num',n),('D',32),('f',n*n*130),('t',n*32)): offs[nm]=(p,m); p+=m
    q,m=offs['f' if kind.startswith('f') else kind]; seg=b[q:q+m]
    if kind=='f': cand=np.flatnonzero((seg>=1)&(seg<=7))
    elif kind=='f0':
        f=seg.reshape(n,n,130); iu=np.triu(np.ones((n,n),bool),1)[:,:,None]&np.ones((1,1,130),bool); cand=np.flatnonzero(((f==0)&iu).ravel())
    else:
        w=0 if E=='L' else 1; ok=(np.arange(m)%2==w) if kind in ('d','num','D') else np.ones(m,bool)
        cand=np.flatnonzero((seg>=1)&(seg<=7)&ok) if ((seg>=1)&ok).any() else np.flatnonzero((seg==0)&ok)
    if kind=='f':  # only upper triangle entries are used
        idx=np.unravel_index(cand,(n,n,130)); cand=cand[idx[0]<idx[1]]
    i=rng.choice(cand); print('edge',E,'kind',kind,'flat index',i,'old',seg[i],'new',seg[i]+1); b[q+i]+=1; break
b.tofile(OUT)
