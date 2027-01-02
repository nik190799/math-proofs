# Second program for the certificate, written separately from certificate.py and colourings.cpp. The facts are stated again, and second.cpp goes through all partitions of the 15 pairs of six points.
# usage: second.py cert.json K  (K=0,1: one half of the partitions; writes second_K.txt)      second.py cert.json sum  (reads both files)      needs the program second in the current folder
import json,sys,subprocess
from fractions import Fraction as F
from math import comb,floor
z=json.load(open(sys.argv[1])); N,K6,U=z['N'],z['K6'],2**z['unit_bits']; assert N==130 and K6==8
if sys.argv[2:]==['sum']:
    a=[list(map(int,open('second_%d.txt'%k).read().split())) for k in (0,1)]; c,l,m=(a[0][i]+a[1][i] for i in range(3)); ok=c==1974452 and l==1382958545 and m==1858984 and all(x[3]>x[4]>0 for x in a)
    print('partitions up to renaming %d; with their renamings %d (the Bell number B(15) = 1382958545); models %d; least v(H) = %.12f, theta = %.12f'%(c,l,m,min(x[3] for x in a)/2**60,a[0][4]/2**60))
    print('CLOSED: every partition was met, and theta < v(H) for every model' if ok else 'NOT CLOSED: counts'); sys.exit(not ok)
def numbers():
    C=comb(N,2); D=F(C*comb(N-2,2),2); r=F(28,5)/(N-2); T=(N-1)*(F(z['a0'])+1); s=16*T/(N*(N-1)); n4=(N-2)*(N-3)
    none=lambda m,k:0
    # name: scale, coefficients of the probabilities of the events, constant, coefficient of alpha, further function of the lines
    FACTS={'F1':(6,{'iso':N-2},0,1,none),
    'F2':(r,{'match':1},(F(N*N*(N-1),8)-F(C,2))/D,(F(N*N*(N-1),8)-C)/D,none),
    'F3':(8*r*r,{'match':s,'path':F(-N*(N-1)*n4)/D,'equi':F(-6*comb(N,3))/D},(F(N,N-1)*T*T+2*C-s*C/2)/D,(4-s)*C/D,none),
    'F4':(30,{'AA':n4},0,0,lambda m,k:m*(m-1)*k),
    'F5':(30,{'AB':n4,'Eq':N-2},0,6,none),
    'F6':(5,{'AArh':n4},0,1,none),
    'F7':(5,{'BBq':n4},0,1,none),
    'F8':(40,{'X':-n4},0,0,lambda m,k:-2*k*(k-1)),
    'F9':(4,{'pent':n4},4,0,none)}
    order=['iso','match','equi','path','Eq','AA','AB','AArh','BBq','X','pent']; choices=[60,45,20,360,120]+[360]*6
    use=[(F(y,U)/FACTS[n][0],FACTS[n]) for n,y in z['facts']]; assert len(use)==9 and all(y>0 for y,_ in use)
    p,u,v=map(F,z['line']); assert v>=0
    for m in (0,1,2,3,4,6):
        for k in range(min((N-m)//2,K6 if m==6 else N)+1):
            assert p*k+u*comb(m,2)+(v*(m-3) if m>=2 else 0)>=sum(y*(f[3]*m*k+f[4](m,k)) for y,f in use),(m,k)
    theta=sum(y*f[2] for y,f in use)+p+u-3*v/C; B=2**60; lam=dict.fromkeys(order,F(0))
    for y,f in use:
        for e,a in f[1].items(): lam[e]+=y*a
    o=[N,floor(theta*B)+1]+[floor(lam[e]/c*B) for e,c in zip(order,choices)]+[z['L_bits']]; S=z['squares']
    def block(q):
        a=[len(q['code']),len(q['L']),len(q['L'][0])]
        for c,st in zip(q['code'],q['states']): a+=[c,len(st)]+[t for x in st for t in x]
        return a+[t for x in q['L'] for t in x]
    o+=block(S['triple'])+block(S['pair'])+[len(S['four'])]
    for q in S['four']: o+=q['pattern']+block(q)
    o+=[len(z['rooted'])]
    for sg,a,b,c,y in z['rooted']: o+=[len(sg)]+sg+[a,b,c,y]
    o+=[z['unit_bits']]
    return o,theta
if __name__=='__main__':
    o,theta=numbers(); K=int(sys.argv[2]); assert K in (0,1); w=subprocess.run(['./second',str(K)],input=' '.join(map(str,o)),text=True,capture_output=True); print(w.stdout,end=''); assert w.returncode==0
    n=w.stdout.split('RESULT')[1].split(); open('second_%d.txt'%K,'w').write(' '.join(n[:4]+[str(o[1])])+'\n')
    ok=int(n[3])>o[1]; print('%s: half %d of the partitions, theta = %.12f, least v(H) = %.12f'%('CLOSED' if ok else 'NOT CLOSED',K,float(theta),int(n[3])/2**60)); sys.exit(not ok)
