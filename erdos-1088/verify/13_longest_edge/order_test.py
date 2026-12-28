# random test of the order facts of Lemma 56 (two centres with three neighbours each): b0,b1 with 3 unit neighbours each, all disjoint unit segments cross, all distances <=1 (diameter graph)
import numpy as np, math
R=np.random.default_rng(1); rho=1/46
def crosses(p,q,r,s):
    c=lambda a,b,d:(b[0]-a[0])*(d[1]-a[1])-(b[1]-a[1])*(d[0]-a[0])
    return c(p,q,r)*c(p,q,s)<0 and c(r,s,p)*c(r,s,q)<0
n=0;A=B=C=0;wA=wB=0
u=lambda t:np.array([math.cos(t),math.sin(t)])
for it in range(3000000):
    mode=it%3; b0=np.zeros(2)
    base=math.pi/3+R.normal()*.05
    if mode==0:   # a0~a1
        d=R.uniform(.02,1); b1=np.array([d,0]); t0=math.acos(d/2)+R.normal()*.03; a0=u(t0)
        t1=math.pi-math.acos(d/2)+R.normal()*.03; a1=b1+u(t1)
        if math.dist(a0,a1)>2*rho: continue
    else:         # a1~b0
        d=1-abs(R.normal())*.02; b1=np.array([d,0]); a0=u(R.uniform(.6,1.2)); a1=b1+u(math.pi+R.normal()*.03)
        if math.dist(a1,b0)>2*rho: continue
    n0=[R.uniform(-1,0)*10**R.uniform(-3,0),R.uniform(0,1)*10**R.uniform(-3,0)]; n1=[R.uniform(-1,0)*10**R.uniform(-3,0),R.uniform(0,1)*10**R.uniform(-3,0)]
    th0=math.atan2(*a0[::-1]); v=a1-b1; th1=math.atan2(v[1],v[0])%(2*math.pi)
    N0=[a0]+[u(th0+x) for x in n0]; N1=[a1]+[b1+u(th1+x) for x in n1]
    P=[b0,b1]+N0+N1
    if max(math.dist(p,q) for p in P for q in P)>1+1e-9: continue
    if not all(crosses(b0,p,b1,q) for p in N0 for q in N1): continue
    n+=1
    if mode==0: A+=1; wA=max(wA,min(math.dist(a0,x) for x in N0[1:]),min(math.dist(a1,x) for x in N1[1:]))
    else: B+=1; wB=max(wB,min(math.dist(a1,x) for x in N1[1:]))
print('valid',n,'a0~a1:',A,wA/rho,' a1~b0:',B,wB/rho,'(must be <=2.001)')
