# solve the terminal flats printed by the C++ mod-p program and compare with the exact list (case off)
import sys;sys.argv=['x','off']
from exact_pairs import *
import pickle,cmath,math
def nm(t):
    if t=='w':return W
    if t=='1':return one
    if t=='s':return side
    if t=='f':return diag
    if t in'rR':return Rr['rR'.index(t)]
    return D['de'.index(t[0])][int(t[1])]
K=[cmath.exp(2j*math.pi*k/5) for k in range(5)]
def orbs(v):
    c,s=K[1].real,K[1].imag;z=complex(v[0],(v[1]-v[0]*c)/s);y=complex(v[3],(v[4]-v[3]*c)/s)
    L=[]
    for a,b in((z,y),(y,z)):
        for k in K:
            for f in(lambda u:u,lambda u:u.conjugate()):
                p,q=f(a)*k,f(b)*k;L.append(tuple(round(t,6)+0. for t in(p.real,p.imag,q.real,q.imag)))
    return min(L)
S=set();fam=0
for l in open('t4.txt'):
    f=[]
    for e in l.split('|')[1].split():
        a,b=e.split('=');f=add(f,vsub(nm(a),nm(b)))
    r=solve(f)
    if r is None:fam+=1;continue
    for x in r:
        if not certified_excluded(f,x):S.add(orbs([float(t.mid()) for t in x[:7]]))
T=set(orbs([float(t) for t in v[:7]]) for v in pickle.load(open('sols_off.pkl','rb'))[0])
print('mod p list',len(S),'families',fam,'exact list',len(T),'common',len(S&T))
# sharpness: pentagon+centre+aligned pentagon of radius 0.37 is tame
P=[0j]+K+[.37*k for k in K]
print('11 points tame:',all(min(b-a for a,b in zip(L,L[1:]))<1e-12 for q in itertools.combinations(P,4) for L in [sorted(abs(a-b) for a,b in itertools.combinations(q,2))]))
