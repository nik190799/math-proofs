# Test of Lemma 10 by brute force: every integer set of 7 or 8 points with span at most 18 and no good five is an instance of a listed type (l5.txt).
import itertools as I, ast
from math import gcd
from functools import reduce
L=18
def rb(Q):
    s=set()
    for a,b in I.combinations(Q,2):
        if b-a in s: return False
        s.add(b-a)
    return True
out={7:[],8:[]}
def rec(a):
    if len(a) in out: out[len(a)].append(tuple(a))
    if len(a)==8: return
    for x in range(a[-1]+1,L+1):
        if not any(rb(q+(x,)) for q in I.combinations(a,4)): rec(a+[x])
rec([0])
Z=set(); G={7:[],8:[]}
for l in open('l5.txt'):
    p=l.split(None,2)
    if p[1] in '78' and p[0]=='Z': Z.add(tuple(map(int,p[2].split())))
    elif p[1] in '78': G[int(p[1])].append(ast.literal_eval(p[2]))
def norm(a):
    g=reduce(gcd,[x-a[0] for x in a]); a=tuple((x-a[0])//g for x in a); return min(a,tuple(a[-1]-x for x in reversed(a)))

sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
def instance(z,T):   # exists integer-linear functional + shift mapping T onto z: assign base points to all choices
    r=len(T[0]); v=[sub(p,T[0]) for p in T]
    def D(B):
        if r==2: return B[0][0]*B[1][1]-B[0][1]*B[1][0]
        a,b,c=B; return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    B=next(c for c in I.combinations(v,r) if D(c)); d=D(B)
    co=[[D([v_ if i==j else B[i] for i in range(r)]) for j in range(r)] for v_ in v]; S=set(z)
    for q in I.permutations(z,r+1):
        im=set()
        for c in co:
            t=sum(x*(y-q[0]) for x,y in zip(c,q[1:]))
            if t%d or q[0]+t//d not in S: break
            im.add(t)
        else:
            if len(im)==len(z): return True
    return False
for m in(7,8):
    q={norm(a) for a in out[m]}; miss=[a for a in q if a not in Z and not any(instance(a,T) for T in G[m])]
    print("size",m,"span<=",L,"classes",len(q),"listed",len(q&Z),"via families",len(q-Z)-len(miss),"MISSING",len(miss),miss[:3],flush=True)
    if miss: raise SystemExit("NOT CLOSED")
print("CLOSED: nothing missing up to span",L)
