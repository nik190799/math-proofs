# Section 6.10: no n-free set of N points for (n,N) = (7,1855) and (8,6055).   needs the program models78 (models.cpp) in the current folder
# usage: certificate.py cert.json K      (K=0,1,2,3: one quarter of the models; all four quarters are needed)
#        certificate.py cert.json step   (the conditions of Lemma 36 or 37 for all patterns of a good six-point set and one more point)
# Reads only the certificate. Checks the inequality of Lemma 16 for all lines, the numbers B_s of Lemma 35, the bounds c of all rooted facts (Lemma 20 with the numbers of Lemma 34), the conditions of the last step, and theta < V(H) for the models H. Exact arithmetic.
import sys,json,subprocess
from fractions import Fraction as F
from math import comb,lcm,isqrt
def need(c,*t):
    if not c: print('NOT CLOSED: check failed:',*t,flush=True); sys.exit(1)
POINTS={7:1855,8:6055}; ON={7:(21,50),8:(43,86)}                  # the number of points; the largest numbers of points on a line and on a circle
ROOTED={7:977,8:668}; LAST={7:12,8:10}                           # the expected numbers of rooted facts and of inequalities of the last step
S_VALUES={7:(4,6,8,10,12,14,16,18),8:(4,8,12,16,20,24,28,30,31,32,36,40)}      # the numbers s of Lemma 35
PART=(751220,762841,849392,754557)                               # the expected numbers of models evaluated in the four parts
B=2**50; CHOICES=[60,45,360,20,120]+[360]*9                      # number of choices behind cnt_0, ..., cnt_13
def load(path):
    z=json.load(open(path)); n=z['n']; need(n in POINTS and z['N']==POINTS[n] and (z['on_line'],z['on_circle'])==ON[n],'number of points'); need(z['unit_bits']==40 and z['L_bits']==16,'units'); need(len(z['rooted'])==ROOTED[n] and len(z['last'])==LAST[n],'number of facts')
    need(all(type(y) is int and y>=0 for _,y in z['facts']) and all(type(q[4]) is int and q[4]>=0 for q in z['rooted']) and all(type(g['y']) is int and g['y']>=0 for g in z['last']),'a negative multiplier'); return z
def crossing(N,s):
    """Lemma 35: the least whole number b >= N that passes the following test. 58 N^2 G(M,b+sM) is a cubic polynomial in M; it is positive at 0, has a positive leading coefficient and a negative discriminant, so it has one real root, and this root is negative."""
    def ok(b):
        a=s-1
        if not(a>0 and b>=N): return False
        c3=2*a**3; c2=6*a*a*b+29*N*s*s-29*N*N; c1=6*a*b*b+58*N*s*b-29*N*N*s+29*N*N; c0=2*b**3-70*N**3+29*N*b*b-29*N*N*b
        return c0>0 and 18*c3*c2*c1*c0-4*c2**3*c0+c2*c2*c1*c1-4*c3*c1**3-27*c3*c3*c0*c0<0
    lo,hi=N-1,100*N*N
    while hi-lo>1:
        m=(lo+hi)//2
        if ok(m): hi=m
        else: lo=m
    need(ok(hi),'crossing bound'); return hi
def facts(n,N,a0,sv=None):
    """(F1) to (F7), (F9), (G1) to (G4) with the largest number L of points on a line, (H_s) and for n = 8 (J_s):  E[sum d_i cnt_i/CHOICES_i] <= c0 + L[f].   returns name -> (d/CHOICES, c0, f), each fact divided by a positive number (scale)"""
    L=ON[n][0]; C=F(N*(N-1),2); n3=N-2; n4=n3*(N-3); D=C*n4/4; r=F(L,n3); Y=(N-1)*(a0+1); w=F(16,N*(N-1))*Y; T={}; none=lambda m,k:0
    def put(name,scale,d,c0,f): T[name]=({i:F(a)/CHOICES[i]/scale for i,a in d.items()},F(c0)/scale,lambda m,k:F(f(m,k))/scale)
    put('F1',L,{0:n3},0,lambda m,k:m*k)
    put('F2',r,{1:1},C*(F(N,4)-F(1,2))/D,lambda m,k:C*(F(N,4)-1)/D*m*k)
    put('F3',8*r*r,{1:w,2:-8,3:-6*comb(N,3)/D},(F(N,N-1)*Y**2+2*C-w*C/2)/D,lambda m,k:(4-w)*C/D*m*k)
    put('F4',L*L,{5:n4},0,lambda m,k:m*(m-1)*k)
    put('F5',L*L,{6:n4,4:n3},0,lambda m,k:L*m*k)
    put('F6',L,{7:n4},0,lambda m,k:m*k)
    put('F7',L,{8:n4},0,lambda m,k:m*k)
    put('F9',4,{10:n4},4,none)
    put('G1',F(N,3),{9:-n4,11:F(n4,3)},0,lambda m,k:-2*k*(k-1))
    put('G2',F(N,3),{13:n4,9:-n4,11:F(n4,3)},0,lambda m,k:m*k-2*k*(k-1))
    put('G3',20,{11:F(2*n4,3),12:n4},2*(L-1),none)
    put('G4',20,{12:n4},4,none)
    for s in S_VALUES[n]:
        b=crossing(N,s); put('H%d'%s,1,{},F(b)/C,lambda m,k,s=s:-max(0,m-s))
        if n==8: put('J%d'%s,10,{},F(N//2*b)/C,lambda m,k,s=s:-k*max(0,m-s))
    return T
def used(z,N):
    T=facts(z['n'],N,F(z['a0'])); f=z['facts']; need(sorted(a for a,_ in f)==sorted(T),'names of the facts'); return [(T[a],F(y,2**z['unit_bits'])) for a,y in f]
def theta(z):                            # Lemma 16 for the sum of the facts
    N=z['N']; C=comb(N,2); Y=used(z,N); p,u,v=map(F,z['line']); need(v>=0,'v')
    for m in range(z['on_line']+1):
        for k in range((N-m)//2+1): need(sum(y*t[2](m,k) for t,y in Y)<=p*k+u*F(m*(m-1),2)+(v*(m-3) if m>=2 else 0),'line inequality',m,k)
    return sum(y*t[1] for t,y in Y)+p+u-3*v/C
def largest(n,sig,s,a,b):
    """Lemma 20: the largest number of further points v with condition a (and b), for s points with the pattern sig. Conditions: 8i+j line (i,j); 64+16i+q circle (i,q); -1 none."""
    e={}; q=0
    for i in range(s):
        for j in range(i+1,s): e[i,j]=e[j,i]=sig[q]; q+=1
    line=lambda c:c<64; ax=lambda c:(c>>3,c&7); ci=lambda c:((c-64)>>4,(c-64)&15)
    def sat(v,c):
        if line(c): i,j=ax(c); return v not in (i,j) and e[v,i]==e[v,j]
        i,k=ci(c); return v!=i and e[v,i]==k
    for c in (a,b): need(c==b==-1 or (0<=c<64 and ax(c)[0]<ax(c)[1]<s) or (c>=64 and ci(c)[0]<s and ci(c)[1] in sig),'condition')
    if b<0: m=ON[n][0] if line(a) else ON[n][1]
    elif line(a) and line(b):
        i,j=ax(a); k,l=ax(b); need(a!=b and not(len({i,j,k,l})==4 and e[i,k]==e[j,l] and e[i,l]==e[j,k]),'the two bisectors could coincide'); m=1
    else: need(line(a) or line(b) or ci(a)[0]!=ci(b)[0],'same centre'); m=2
    return max(0,m-sum(sat(v,a) and (b<0 or sat(v,b)) for v in range(s)))
SIZE={3:3,6:4,10:5}                      # number of pairs -> number of points
def last_step(z,N,rows=None):
    """the sum over the inequalities of Lemma 36 (n=7) or 37 (n=8) of (multiplier)*phi(type), for each type.  f=(sf/2^16)^2, a=(sa/2^16)^2, b=(sb/2^16)^2.  With rows: the condition on f is checked for each row (six types, number j of points common to all reasons)."""
    n=z['n']; ty=z['types']; ix={m:i for i,m in enumerate(ty)}; need(len(ix)==len(ty) and 0 in ix,'types'); o=ix[0]; r=F(N-6,6*(N-5)); q=F(1,2**16); P=[F(0)]*len(ty); least=[]
    for g in z['last']:
        sf,sa=g['sf'],g['sa']; y=F(g['y'],2**z['unit_bits'])*10/6; need(len(sf)==len(ty) and all(type(s) is int and s>=0 for s in sf) and sf[o]==0 and type(sa) is int and 0<sa<2**16,'data of the last step'); rhs=[F(1)]*4
        if n==8:
            b=F(g['sb'],2**16); r7=F(N-7,7*(N-6)); need(b>0 and b*b<r7,'b')
            for j in range(4): h=isqrt(2**60//(7-j))+1; need(F(h,2**30)**2>=F(1,7-j),'root'); rhs[j]=1+max(F(0),F(h,2**30)-b)**2/(r7-b*b)      # the root is rounded upwards
        if rows is not None:
            x=[F(sum(sf[ix[m]]**2 for m in l[:6]),2**32)-rhs[l[6]] for l in rows]; need(min(x)>=0,'condition on f'); least.append(min(x))
        for i,s in enumerate(sf): P[i]+=y*((max(0,s-sa)*q)**2 if i!=o else (sa*q)**2-r)
    return list(zip(ty,P)),least
def star_rows(z):
    r=subprocess.run(['./models78','stars'],capture_output=True,text=True); need(r.returncode==0,'stars'); L=[tuple(map(int,l.split())) for l in r.stdout.split('\n') if l]; (tot,good,k),L=L[0],L[1:]
    bell=[1,1,2,5,15,52,203]; need(tot==sum(comb(6,j)*15**(6-j)*bell[j] for j in range(7))==17858633 and good==1 and k==len(L)==len(set(L))==1472,'number of patterns')
    need(all(len(l)==7 and 0<=l[6]<=3 for l in L) and {m for l in L for m in l[:6]}|{0}==set(z['types']) and len(z['types'])==114,'types'); return L
def numbers(z,N,pen):                    # the whole numbers for models.cpp; every rounding makes V(H) smaller
    n=z['n']; lam=[F(0)]*14
    for t,y in used(z,N):
        for i,d in t[0].items(): lam[i]+=y*d
    out=[(a*B).__floor__() for a in lam]; P=comb(N-2,2); p1=F(2*(N-4),P); p2=F(1,P)
    W=[[F(comb(3,q)*comb(N-3,3-q),comb(N,3))/c for q,c in enumerate((20,180,180,20))],[(1-p1-p2)/180,p1/720,p2/180],[F(1,N-4)/720,(1-F(1,N-4))/360]]      # as in Section 5.8 (a), (b), (c)
    D=[lcm(*(x.denominator for x in w)) for w in W]; need(all(d<2**49 for d in D),'denominator'); out+=D+[50-2*z['L_bits']]
    for w,d in zip(W,D): out+=[int(x*d) for x in w]
    S=z['squares']
    def block(q):
        need(len(q['code'])==len(q['states'])==len(set(q['code'])),'states'); r=[len(q['L']),len(q['L'][0])]
        for c,l in zip(q['code'],q['states']): need(all(len(x)==2 and 0<=x[0]<len(q['L']) for x in l),'row'); r+=[c,len(l)]+[a for x in l for a in x]
        need(all(len(x)==r[1] for x in q['L']),'matrix'); return r+[a for x in q['L'] for a in x]
    need(S['triple']['code']==[0,1,2] and len(S['pair']['code'])==203,'patterns of the squares'); out+=block(S['triple'])+block(S['pair'])+[len(S['four'])]; need(len({tuple(q['pattern']) for q in S['four']})==len(S['four']),'patterns of the squares')
    for q in S['four']: need(len(q['pattern'])==6,'pattern'); out+=q['pattern']+[len(q['code'])]+block(q)
    out.append(len(z['rooted'])); choices={3:120,4:360,5:720}
    for sig,a,b,c,y in z['rooted']:
        need(len(sig) in SIZE and all(0<=x<=max([-1]+sig[:i])+1 for i,x in enumerate(sig)),'pattern'); s=SIZE[len(sig)]; need(c>=largest(n,sig,s,a,b),'bound of Lemma 20'); y=F(y,2**z['unit_bits'])*B
        out+=[s]+sig+[a,b,(y*F(N-s,choices[s]*(6-s))).__floor__(),(y*F(c,choices[s])).__ceil__()]
    out.append(len(pen)); out+=[x for m,p in pen for x in (m,(p*B).__ceil__())]; need(all(type(x) is int for x in out),'whole numbers'); return ' '.join(map(str,out))
if __name__=='__main__':
    need(len(sys.argv)==3 and sys.argv[2] in ('0','1','2','3','step'),'arguments'); z=load(sys.argv[1]); n,N=z['n'],z['N']
    if sys.argv[2]=='step':
        L=star_rows(z); _,x=last_step(z,N,L); print('n = %d, N = %d: 17858632 patterns with A+v not good, %d different rows, %d types; least reserve in the condition on f: %.6f'%(n,N,len(L),len(z['types']),min(map(float,x)))); print('CLOSED: the condition on f holds for the %d inequalities of the last step'%len(x)); sys.exit(0)
    K=int(sys.argv[2]); t=theta(z); print('n = %d, N = %d, E V(H) <= theta = %.12f'%(n,N,float(t)),flush=True); pen,_=last_step(z,N)
    r=subprocess.run(['./models78',str(K)],input=numbers(z,N,pen),text=True,capture_output=True); print(r.stdout,end=''); need(r.returncode==0,'exit code of models78')
    w=r.stdout.split(); need('five-point patterns 115975, usable models of five points 1231\n' in r.stdout and int(w[w.index('evaluated')+1])==PART[K],'number of models'); m=F(int(w[w.index('MIN')+1]),B)
    ok=t<m; print('%s: part %d of the models, least V(H) = %.12f %s theta'%('CLOSED' if ok else 'NOT CLOSED',K,float(m),'>' if ok else '<=')); sys.exit(not ok)
