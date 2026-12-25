# second check of every 5-/6-point lemma. (1) squared-length formulation (one unknown per colour; all 4-point Gram determinants 0; colours invertible) + real roots;
# (2) Levenberg-Marquardt tries to realise it (distinct points); plant: each lemma with one equality dropped.
import sys,pickle,itertools as I,numpy as np,sympy
from scipy.optimize import least_squares
from ceg import SG
def second(m,eqs,neq=()):
    pr={}
    def f(e):
        while pr.get(e,e)!=e: e=pr[e]
        return e
    for a,b in eqs: pr[f(a)]=f(b)
    E=list(I.combinations(range(m),2)); r=sorted({f(e) for e in E}); cnt={x:sum(f(e)==x for e in E) for x in r}; r.sort(key=lambda x:-cnt[x]); nm={x:('1' if i==0 else f'z({i})') for i,x in enumerate(r)}
    k=len(r)-1; d=lambda a,b:'0' if a==b else nm[f((min(a,b),max(a,b)))]
    G=[]
    for q in I.combinations(range(m),4):
        o=q[0]; g=lambda i,j:f'(({d(o,i)})+({d(o,j)})-({d(i,j)}))'
        a,b,c=q[1:]; G.append(f'({g(a,a)})*(({g(b,b)})*({g(c,c)})-({g(b,c)})^2)-({g(a,b)})*(({g(a,b)})*({g(c,c)})-({g(b,c)})*({g(a,c)}))+({g(a,c)})*(({g(a,b)})*({g(b,c)})-({g(b,b)})*({g(a,c)}))')
    s=[f'z({i})' for i in range(1,k+1)]+[f'({nm[f(a)]})-({nm[f(b)]})' for a,b in neq]
    if any(f(a)==f(b) for a,b in neq): return True
    if k==0: s=['1']; k=1
    # triangle inequality 16A^2>=0 checked only through real positive roots
    cmd=f'''if(defined(R)){{kill R;}} ring R=0,(z(1..{k})),dp; option(redSB); ideal J={','.join(G)}; J=std(J); ideal S={','.join(s)}; int i; ideal Q; int ch=1;
while(ch and reduce(1,J)!=0){{ ch=0; for(i=1;i<=size(S);i++){{ if(reduce(1,J)==0){{break;}} Q=std(quotient(J,S[i])); if(size(reduce(Q,J))>0){{ch=1;J=std(Q);}} }} }}
print("D="+string(dim(J))); if(dim(J)==0){{ ideal U=finduni(J); for(i=1;i<=ncols(U);i++){{print("U="+string(U[i]));}} }} kill i,ch;'''
    o=SG.run(cmd,20)
    if o is None or '?' in o: return 'time' if o is None else o[:200]
    D=[int(l[2:]) for l in o.split('\n') if l.startswith('D=')][0]
    if D==-1: return True
    if D==0:
        for l in o.replace('\\\n','').split('\n'):
            if l.startswith('U='):
                P=sympy.Poly(sympy.sympify(l[2:].replace('^','**').replace('(','').replace(')','')))
                if P.count_roots(0,None)==0: return True   # no positive squared length
    return ('dim',D)
def lm(m,eqs,neq=(),tries=12,rng=np.random.default_rng(1)):
    E=np.array(eqs); best=9
    def F(v):
        P=v.reshape(-1,2); d=lambda e:((P[e[:,0]]-P[e[:,1]])**2).sum(1)
        D=[((P[i]-P[j])**2).sum() for i,j in I.combinations(range(m),2)]; s=sum(D)/len(D)
        return np.concatenate([(d(E[:,0])-d(E[:,1]))/s,[s-1],1e-13*v])
    for _ in range(tries):
        r=least_squares(F,rng.normal(size=2*m),method='lm',max_nfev=300); P=r.x.reshape(-1,2); D=[((P[i]-P[j])**2).sum() for i,j in I.combinations(range(m),2)]
        g=lambda e:((P[e[0]]-P[e[1]])**2).sum()
        if abs(r.fun).max()<1e-9 and min(D)>1e-4*max(D) and all(abs(g(a)-g(b))>1e-4 for a,b in neq): return True
    return False
if __name__=='__main__':
    import collections
    h=collections.Counter(); sol=[0,0]; pl=[0,0]; seen=set()
    for fn in sys.argv[1:]:
        for l in pickle.load(open(fn,'rb'))[1]:
            if l[0] not in('eq','neq'): h[l[0]]+=1; continue
            if str(l) in seen: continue
            seen.add(str(l)); neq=l[3] if l[0]=='neq' else (); r=second(l[1],l[2],neq); h[l[0],l[1],str(r)]+=1; sol[lm(l[1],l[2],neq)]+=1
            i=len(seen)%len(l[2]); pl[lm(l[1],l[2][:i]+l[2][i+1:],neq)]+=1
            if r is not True: print(l,r)
    print('second formulation',dict(h)); print('LM realises lemma (no,yes)',sol,'; realises with one equality dropped (no,yes)',pl)
