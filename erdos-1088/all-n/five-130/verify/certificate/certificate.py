# Section 7 of five-130.md: no 5-free set of N=130 points has at most 6 points on every line, no line with exactly 5 points, at most 8 mirrored pairs at every line with 6 points, and at most 20 points on a circle about one of its points.
# usage: certificate.py cert.json K      (K=0,1,2,3: one quarter of the models; all four quarters are needed)      needs the program colourings in the current folder
# Reads only the certificate. Checks the inequality of Lemma 16 for all lines, the bounds c of all rooted facts (Lemma 20), and theta < v(H) for the models H. Exact arithmetic.
import sys,json,subprocess
from fractions import Fraction as F
from math import comb,lcm
CHOICES=[60,45,360,20,120]+[360]*6       # number of choices behind cnt_0, ..., cnt_10
B=2**50
def facts(N,a0):
    """(F1) to (F9) of Lemma 19:  E[sum d_i cnt_i/CHOICES_i] <= c0 + L[f].   returns name -> (d/CHOICES, c0, f), each fact divided by a positive number (scale)"""
    C=F(N*(N-1),2); n3=N-2; n4=n3*(N-3); D=C*n4/4; r=F(28,5)/n3; Y=(N-1)*(a0+1); s=F(16,N*(N-1))*Y; T={}
    def put(name,scale,d,c0,f): T[name]=({i:F(a)/CHOICES[i]/scale for i,a in d.items()},F(c0)/scale,lambda m,k:F(f(m,k))/scale)
    put('F1',6,{0:n3},0,lambda m,k:m*k)
    put('F2',r,{1:1},C*(F(N,4)-F(1,2))/D,lambda m,k:C*(F(N,4)-1)/D*m*k)
    put('F3',8*r*r,{1:s,2:-8,3:-6*comb(N,3)/D},(F(N,N-1)*Y**2+2*C-s*C/2)/D,lambda m,k:(4-s)*C/D*m*k)
    put('F4',30,{5:n4},0,lambda m,k:m*(m-1)*k)
    put('F5',30,{6:n4,4:n3},0,lambda m,k:6*m*k)
    put('F6',5,{7:n4},0,lambda m,k:m*k)
    put('F7',5,{8:n4},0,lambda m,k:m*k)
    put('F8',40,{9:-n4},0,lambda m,k:-2*k*(k-1))
    put('F9',4,{10:n4},4,lambda m,k:0)
    return T
def largest(sig,s,a,b):
    """Lemma 20: the largest number of further points v with condition a (and b), for s points with the pattern sig. Conditions: 8i+j axis(i,j); 64+16i+q circle(i,q); -1 none."""
    e={}; q=0
    for i in range(s):
        for j in range(i+1,s): e[i,j]=e[j,i]=sig[q]; q+=1
    axis=lambda c:c<64; ax=lambda c:(c>>3,c&7); ci=lambda c:((c-64)>>4,(c-64)&15)
    def sat(v,c):
        if axis(c): i,j=ax(c); return v not in (i,j) and e[v,i]==e[v,j]
        i,k=ci(c); return v!=i and e[v,i]==k
    for c in (a,b):
        if c>=0: assert (axis(c) and ax(c)[0]<ax(c)[1]<s) or (not axis(c) and ci(c)[0]<s and ci(c)[1] in sig)
    if b<0: n=6 if axis(a) else 20
    elif axis(a) and axis(b):
        i,j=ax(a); k,l=ax(b); assert a!=b and not (len({i,j,k,l})==4 and e[i,k]==e[j,l] and e[i,l]==e[j,k]),'bisectors could coincide'; n=1
    else: assert axis(a) or axis(b) or ci(a)[0]!=ci(b)[0],'same centre'; n=2
    return max(0,n-sum(sat(v,a) and (b<0 or sat(v,b)) for v in range(s)))
SIZE={3:3,6:4,10:5}                      # number of pairs -> number of points
def used(z,N): T=facts(N,F(z['a0'])); return [(T[n],F(y,2**z['unit_bits'])) for n,y in z['facts']]
def theta(z):                            # Lemma 16 for the sum of the facts
    N,K6=z['N'],z['K6']; C=comb(N,2); Y=used(z,N); assert len(Y)==9 and all(y>=0 for _,y in Y); p,u,v=map(F,z['line']); assert v>=0
    for m in (0,1,2,3,4,6):               # no line with exactly 5 points
        for k in range((min(K6,(N-6)//2) if m==6 else (N-m)//2)+1):
            assert sum(y*t[2](m,k) for t,y in Y)<=p*k+u*F(m*(m-1),2)+(v*(m-3) if m>=2 else 0),('line inequality',m,k)
    return sum(y*t[1] for t,y in Y)+p+u-3*v/C
def numbers(z,N):                        # the whole numbers for colourings.cpp
    lam=[0]*11
    for t,y in used(z,N):
        for i,d in t[0].items(): lam[i]+=y*d
    out=[(a*B).__floor__() for a in lam]; P=comb(N-2,2); p1=F(2*(N-4),P); p2=F(1,P)
    W=[F(comb(3,q)*comb(N-3,3-q),comb(N,3))/n for q,n in enumerate((20,180,180,20))]          # two random triples with q common points; ordered pairs of triples in six points with q common points
    W+=[(1-p1-p2)/180,p1/720,p2/180]     # two random pairs of further points: disjoint, one common point, equal; 15*2 roots times 6, 24, 6 ordered pairs of pairs
    W+=[F(1,N-4)/720,(1-F(1,N-4))/360]   # two random further points: equal, different
    d=lcm(*[x.denominator for x in W]); out+=[d,50-2*z['L_bits']]+[int(x*d) for x in W]; S=z['squares']; assert 8<=z['L_bits']<=20
    def block(q):
        assert len(q['code'])==len(q['states']); r=[len(q['L']),len(q['L'][0])]
        for c,l in zip(q['code'],q['states']): r+=[c,len(l)]+[a for x in l for a in x]
        return r+[a for x in q['L'] for a in x]
    assert S['triple']['code']==[0,1,2] and len(S['pair']['code'])==203; out+=block(S['triple'])+block(S['pair'])+[len(S['four'])]
    for q in S['four']: out+=q['pattern']+[len(q['code'])]+block(q)
    out.append(len(z['rooted'])); choices={3:120,4:360,5:720}
    for sig,a,b,c,y in z['rooted']:
        s=SIZE[len(sig)]; assert y>=0 and c>=largest(sig,s,a,b); y=F(y,2**z['unit_bits'])*B; out+=[s]+sig+[a,b,(y*F(N-s,choices[s]*(6-s))).__floor__(),(y*F(c,choices[s])).__ceil__()]
    return ' '.join(map(str,out))
if __name__=='__main__':
    z=json.load(open(sys.argv[1])); K=int(sys.argv[2]); assert z['N']==130 and z['K6']==8 and len(z['rooted'])==469 and K in range(4)
    t=theta(z); print('N = 130, E v(H) <= theta = %.12f'%float(t),flush=True)
    r=subprocess.run(['./colourings',str(K)],input=numbers(z,130),text=True,capture_output=True); print(r.stdout,end=''); assert r.returncode==0
    w=r.stdout.split(); n=int(w[w.index('evaluated')+1]); m=F(int(w[w.index('MIN')+1]),B); assert n==(751220,762841,673590,754557)[K]
    ok=t<m; print('%s: part %d of the models, least v(H) = %.12f %s theta'%('CLOSED' if ok else 'NOT CLOSED',K,float(m),'>' if ok else '<=')); sys.exit(not ok)
