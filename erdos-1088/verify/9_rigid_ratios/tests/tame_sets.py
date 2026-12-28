# True tame sets S > B = {O, e^{ikt}} with (H), for the test of all_points.cpp.  usage: tame_sets.py OUT SEED [NUMBER]: a random choice of NUMBER (default all) of the sets is written.
# Points: common points of two curves of B (bisectors, circles about a point of B with a distance of B), then random greedy extension with full 4-point tests.
import numpy as np,itertools,random,sys,math
rnd=random.Random(int(sys.argv[2]) if __name__=='__main__' else 9); E=1e-9
def tame4(D,q):
    v=sorted(D[a][b] for a,b in itertools.combinations(q,2)); return any(v[i+1]-v[i]<E for i in range(5))
def cand(B):
    n=len(B); D=abs(B[:,None]-B[None,:]); R=sorted(set(np.round(D[np.triu_indices(n,1)],12))); R=[r for i,r in enumerate(R) if i==0 or r-R[i-1]>1e-9]
    C=[(b,r) for b in B for r in R]; L=[]
    for i in range(n):
        for j in range(i): L.append(((B[i]+B[j])/2,(B[i]-B[j])*1j/abs(B[i]-B[j])))
    Z=[]
    for (a,r),(b,s) in itertools.combinations(C,2):
        d=abs(a-b)
        if d<1e-9 or d>r+s+1e-12 or d<abs(r-s)-1e-12: continue
        x=(d*d+r*r-s*s)/2/d; h=math.sqrt(max(0,r*r-x*x)); u=(b-a)/d; Z+= [a+u*(x+1j*h),a+u*(x-1j*h)]
    for (m,u),(a,r) in itertools.product(L,C):
        w=(a-m)/u; q=r*r-w.imag**2
        if q<-1e-12: continue
        q=math.sqrt(max(q,0)); Z+=[m+u*(w.real+q),m+u*(w.real-q)]
    Z=np.array(Z); Z=Z[np.argsort(np.round(Z.real,7)*1e4+Z.imag)]; o=[]
    for z in Z:
        if abs(abs(z)-1)<1e-7: continue
        if all(abs(z-w)>1e-7 for w in o[-40:]) and np.min(abs(B-z))>1e-6: o.append(z)
    return o
def Hok(S,z=None):
    n=len(S)
    P=np.array(S)
    for i in range(n):
        d=np.sort(abs(P-P[i]))
        for k in range(1,n-4):
            if d[k+4]-d[k]<1e-8: return False
    for i,j in itertools.combinations(range(n),2):
        c=((P-P[i])*np.conj(P[j]-P[i])).imag/abs(P[j]-P[i])
        if (abs(c)<1e-8).sum()>3: return False
    return True
def main():
    out=open(sys.argv[1],'w'); cnt=0
    sp3=[math.pi*2/k for k in (7,8,9,10,11,12,13,14,15,16,18,20,24,30)]; sp4=[x for x in sp3 if 4*x<math.pi]
    T=[('0123',x) for x in sp3 if 3*x<math.pi]+[('0124',x) for x in sp4]+[('0123',x) for x in (2*math.asin(.5/math.sqrt(2)),math.acos(.8),math.acos(.75),.44,1.0138+.003,1.03,1.0405,1.043,1.0457,1.047,1.0471)]
    T+=[('0123',rnd.uniform(1.014,1.0471)) for _ in range(14)]+[('0123',rnd.uniform(.09,1.01)) for _ in range(8)]+[('0124',rnd.uniform(.07,.78)) for _ in range(6)]
    for sh,t in T:
        m=3 if sh=='0123' else 5
        B=np.array([0]+[np.exp(1j*(2*int(k)-m)*t/2) for k in sh]); cs=cand(B); G=[]
        for z in cs:
            P=np.append(B,z); D=abs(P[:,None]-P[None,:])
            if all(tame4(D,(5,)+q) for q in itertools.combinations(range(5),3)): G.append(z)
        res=set()
        for tr in range(60):
            S=list(B); I=[]; o=list(range(len(G))); rnd.shuffle(o)
            if tr%3==1: o.sort(key=lambda i:abs(G[i])*rnd.uniform(.8,1.2))
            if tr%3==2: p=rnd.choice(B[1:]); o.sort(key=lambda i:abs(G[i]-p)*rnd.uniform(.8,1.2))
            for i in o:
                P=np.array(S+[G[i]]); n=len(P)-1; D=abs(P[:,None]-P[None,:])
                if D[n][:n].min()<1e-6: continue
                if all(tame4(D,(n,)+q) for q in itertools.combinations(range(n),3)) and Hok(P): S=list(P); I.append(i)
            if I: res.add(tuple(sorted(I)))
        res=sorted(res,key=lambda r:-len(r))[:12]
        for r in res: out.write('%s %.17g %d %s\n'%(sh,t,len(r),' '.join('%.17g %.17g'%(G[i].real,G[i].imag) for i in r))); cnt+=1
        print(sh,'%.5f'%t,'cand',len(G),'sizes',[len(r) for r in res],flush=True)
    print('sets',cnt)
    out.close()
    if len(sys.argv)>3:
        l=open(sys.argv[1]).readlines(); open(sys.argv[1],'w').writelines(rnd.sample(l,min(len(l),int(sys.argv[3]))))
if __name__=='__main__': main()
