# The 43 one-parameter families of fives on a circle: upper bound for the number of further points, for every parameter value
# at which the largest arc is at most 1/2 (all angles in units of a full turn). usage: cover.py path-of-bound TARGET
import re,subprocess,sys,pickle,os
from fractions import Fraction as F
from math import lcm,gcd
from enumerate_fives import verts,eqs,C as CH
BIN=os.path.abspath(sys.argv[1]); T=int(sys.argv[2]); WIDTH=F(1,10000)
one=pickle.load(open('strata.pkl','rb'))['one']; assert len(one)==43
fam={}
for n,R in enumerate(one):                         # arcs(t) = v0 + s t, integer slopes s, 0 < t < top
    v0,v1=verts(R); D=[b-a for a,b in zip(v0,v1)]; M=lcm(*[x.denominator for x in D]); s=[int(x*M) for x in D]; g=gcd(*s)
    s=[x//g for x in s]; top=F(g,M); L=lcm(*[x.denominator for x in v0])
    lo,hi=F(0),top                                 # cut to: every arc <= 1/2
    for a,b in zip(v0,s):
        if b>0: hi=min(hi,(F(1,2)-a)/b)
        elif b<0: lo=max(lo,(F(1,2)-a)/b)
        elif a>F(1,2): hi=F(-1)
    fam[f'M{n}']=(v0,s,L,lo,hi,top)
arcs=lambda f,t:[a+b*t for a,b in zip(f[0],f[1])]
def th(f): return ' '.join(f'{int(sum(f[0][:k],F(0))*f[2])} {sum(f[1][:k])}' for k in range(5))
def rng(lo,hi): d=lo.denominator*hi.denominator; return f'{int(lo*d)} {int(hi*d)} {d}'
def mirror(a): return any(all(a[(k+i)%5]==a[(k-1-i)%5] for i in range(5)) for k in range(5))
line=lambda n,f,lo,hi: f"{n} 1 {f[2]} {th(f)} {rng(lo,hi)}\n"
run=lambda args,inp,**e: subprocess.run([BIN]+args,input=inp,capture_output=True,text=True,env={**os.environ,**e},check=True).stdout
inp='';used={}
for n,f in fam.items():
    if f[3]>f[4]: print(n,'always has an arc > 1/2'); continue
    if f[3]==f[4]: print(n,'has all arcs <= 1/2 for one t only: t =',f[3]); used[n]=f; continue
    used[n]=f; inp+=line(n,f,f[3],f[4])
print('families',len(fam),'with a parameter value where all arcs are <= 1/2:',len(used))
out=run(['1e-7','0',str(T),'60000'],inp); print(out,end='')
pts={n:set() for n in used}; sides=[]; seen=set(); cur=None; bad=0; ncl=0
# 'free' = points counted on curves that serve every scalene triple (a curve serving all triples). The text (Method for
# Claim C12(ii), Candidates) needs that no such curve occurs: assert free 0 for the main intervals, the sides and the points.
FREE=[int(x) for x in re.findall(r'^M\d+ boxes .* free (\d+) ',out,re.M)]; assert len(FREE)==len([1 for f in used.values() if f[3]<f[4]])
assert max(FREE)==0,'a curve serves all scalene triples on a main interval'
E=eqs(list(CH))                                    # all coincidences of two chords
for n,f in used.items():
    if f[3]==f[4]: pts[n].add(f[3])
    for e in E:
        c=sum(F(x)*y for x,y in zip(e,f[0])); d=sum(x*y for x,y in zip(e,f[1]))
        if d and f[3]<=-c/d<=f[4]: pts[n].add(-c/d)
nsp=sum(map(len,pts.values()))
for l in out.splitlines():
    m=re.match(r'(M\d+) boxes',l)
    if m: cur=m[1]; seen.add(cur); continue
    m=re.search(r'bad \[(.*),(.*)\] of',l)
    if not m: continue
    a,b=F(m[1]),F(m[2]); ncl+=1; f=used[cur]; t=None
    for slack in (F(1,10**9),WIDTH*F(9,10)):       # a fraction with a small denominator in the cluster, or close to it
        for q in range(1,200):
            p=round((a+b)/2*q)
            if t is None and a-slack<=F(p,q)<=b+slack and f[3]<=F(p,q)<=f[4]: t=F(p,q)
    if t is None or a<t-WIDTH*F(99,100) or b>t+WIDTH*F(99,100): bad+=1; print('NOT LOCATED',cur,m[0]); continue
    pts[cur].add(t)
    for sg in (1,-1):
        t2=t+sg*WIDTH; lo,hi=max(f[3],min(t,t2)),min(f[4],max(t,t2))
        if lo>=hi: continue
        assert t in (lo,hi)
        nm=f"{cur}@{t}{'+' if sg>0 else '-'}|s"
        if all(x[0]!=nm for x in sides): sides.append((f"{cur}@{t}{'+' if sg>0 else '-'}|s",f,lo,hi))
assert seen=={n for n,f in used.items() if f[3]<f[4]}
print('clusters',ncl,'not located',bad,'special parameters (two chords equal)',nsp,'sides',len(sides))
with open('sides.txt','w') as o:
    for s in sides: o.write(line(*s))
r=run([str(1e-7),'0',str(T)],open('sides.txt').read(),FULL='1',CLAIMS='claims.txt')
sb={l.split()[0]:int(l.split()[2]) for l in r.splitlines()}; assert len(sb)==len(sides)
assert all(l.split()[6]=='0' for l in r.splitlines()),'free curve on a side'
print(r,end=''); print('SIDES largest bound',max(sb.values()))
P={}
for n,S in pts.items():
    for t in S:
        a=arcs(used[n],t)
        if min(a)<=0: print('two points coincide at',n,t); continue
        if mirror(a): print('mirror-symmetric, not treated here:',n,t,'arcs',*a); continue
        D=lcm(*[x.denominator for x in a]); P[f"{n}@{t}:{D}"]=f"0 {D} "+' '.join(str(int(sum(a[:k],F(0))*D)) for k in range(5))
r=run([],''.join(f'{k} {v}\n' for k,v in P.items())); pb={l.split()[0]:int(l.split()[2]) for l in r.splitlines()}; assert len(pb)==len(P)
assert all(l.split()[8]=='0' for l in r.splitlines()),'free curve at a point'
print(r,end=''); print('POINTS',len(pb),'largest bound',max(pb.values()))
print('FREE curves (serving all scalene triples): main intervals',max(FREE),'sides 0 points 0')
print('RESULT','OK' if bad==0 and max(sb.values())<=T and max(pb.values())<=T else 'NOT CLOSED','at most',T,'further points')
