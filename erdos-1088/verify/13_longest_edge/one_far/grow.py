# real tame sets N with a far point x=0 (|xp|>|qr|), grown by intersecting curves of Lemma 1; every one with class sizes on a tested path must occur in the level files.
import random,itertools as I,math,sys,collections,time
from snd_pat import pat
random.seed(int(sys.argv[1])); T=float(sys.argv[2]); D=''
def load(f):
    try: return {tuple(l.split()) for l in open(D+f).read().split('\n') if l}
    except FileNotFoundError: return set()
files={'00112':'p_01201.4','001122':'q6','0001122':'q7','001123':'p_01230120.5','0011223':'p_01230120.6','00112233':'p_01230123.7','0001123':'z6','00123':'p_01230120.4'}
F={k:load(v) for k,v in files.items()}; print({k:len(v) for k,v in F.items()})
def canon(P):  # points; class sizes decreasing
    r=[abs(p)**2 for p in P]; g=[]
    for p in P:
        for c in g:
            if abs(abs(c[0])-abs(p))<1e-7: c.append(p); break
        else: g.append([p])
    if max(map(len,g))>3: return None
    m=len(P); lab={}; al=pat(P); 
    if al is None: return None
    q=0; col={}; pr=list(I.combinations(range(m),2)); ix={id(p):i for i,p in enumerate(P)}
    for (a,b),v in zip(pr,al): col[a,b]=col[b,a]=v
    IDX={p:i for i,p in enumerate(P)}; g.sort(key=len,reverse=True); best=None; sz=[len(c) for c in g]
    for o in I.permutations(range(len(g))):
        if [len(g[i]) for i in o]!=sz: continue
        for ps in I.product(*[list(I.permutations(g[i])) for i in o]):
            s=[IDX[p] for c in ps for p in c]; h={}; t=tuple(h.setdefault(col[s[a],s[b]],len(h)) for b in range(1,m) for a in range(b))
            if best is None or t<best: best=t
    # class labels of the files: sizes as in the path (labels sorted: larger classes first)
    return ''.join(str(i)*k for i,k in enumerate(sz)),''.join(chr(48+c) for c in best)
def cc(c1,r1,c2,r2):
    d=abs(c2-c1)
    if d<1e-9 or d>r1+r2 or d<abs(r1-r2): return []
    a=(r1*r1-r2*r2+d*d)/(2*d); h=math.sqrt(max(0,r1*r1-a*a)); u=(c2-c1)/d; return [c1+a*u+1j*h*u,c1+a*u-1j*h*u]
def lc(p,q,c,r):
    m=(p+q)/2; u=(q-p)/abs(q-p); s=((c-m)*u.conjugate()).real; f=c-s*u
    if abs(s)>r: return []
    h=math.sqrt(r*r-s*s); return [f+1j*h*u,f-1j*h*u]
def ll(p,q,a,b):
    m=(p+q)/2;u=1j*(q-p);n=(b-a);k=(a+b)/2; den=(u*n.conjugate()).real
    if abs(den)<1e-9: return []
    return [m+u*(((k-m)*n.conjugate()).real/den)]
st=collections.Counter(); miss=[]; t0=time.time(); keep=[]
while time.time()-t0<T:
    s=random.choice([.15,.3,.45,.6]); N=[1+s*complex(random.random()-.5,random.random()-.5) for _ in range(random.choice([2,3]))]
    if random.random()<.6: N[1]=N[0].conjugate()
    for step in range(9):
        al=[0]+N; cur=[]
        for p in N: cur.append(('c',0,abs(p)))
        for p,q in I.combinations(N,2): cur.append(('l',p,q)); cur+=[('c',p,abs(p-q)),('c',q,abs(p-q))]
        for _ in range(6): p,q,r=[random.choice(N) for _ in range(3)]; cur.append(('c',p,abs(q-r))) if q!=r else 0
        C=[]
        pairs=list(I.combinations(cur,2)); random.shuffle(pairs)
        for A,B in pairs[:150]:
            if A[0]=='l'and B[0]=='l': z=ll(A[1],A[2],B[1],B[2])
            elif A[0]=='l': z=lc(A[1],A[2],B[1],B[2])
            elif B[0]=='l': z=lc(B[1],B[2],A[1],A[2])
            else: z=cc(A[1],A[2],B[1],B[2])
            C+=z
        ok=[]
        for z in C:
            if any(abs(z-p)<1e-3 for p in N): continue
            M=N+[z]; dm=max(abs(p-q) for p,q in I.combinations(M,2))
            if min(map(abs,M))<=dm+1e-6: continue
            if sum(abs(abs(p)-abs(z))<1e-7 for p in N)>2: continue
            if all((lambda r:r is not None and len(set(r))<6)(pat([z]+list(t))) for t in I.combinations(al,3)): ok.append(z)
        if not ok: break
        N=N+[random.choice(ok)]
        c=canon(N)
        if c is None: break
        st[c[0]]+=1
        if len(N)>=5:
          # H1 conditions
          if c[0] in F:
            st[c[0],'in file' if c in F[c[0]] else 'MISSING']+=1
            if c not in F[c[0]]: miss.append((c,N))
            w=list(c[1]); i,j=random.sample(range(len(w)),2)
            if w[i]!=w[j]:
                w[i],w[j]=w[j],w[i]; h={}; st[c[0],'planted found' if (c[0],''.join(chr(48+h.setdefault(x,len(h))) for x in w)) in F[c[0]] else 'planted missing']+=1
for k,v in sorted(st.items(),key=str): print(k,v)
for c,N in miss[:5]: print('MISS',c,[ (round(z.real,4),round(z.imag,4)) for z in N])
sys.exit(1 if miss else 0)
