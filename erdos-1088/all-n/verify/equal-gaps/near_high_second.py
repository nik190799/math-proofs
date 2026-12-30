# Second program for Step 3 (and the bound 4 in Step 7) of Lemma S9, in ordinary floating point: all low points c that can stand beside a far point p of class m, from the equations, and the largest sets of them by direct comparison of distances. Reads vertical.txt, and plane_0.txt, ...,
# plane_5.txt for one purpose only: for p on x=5/2 the equations also allow all points c on parts of the circles round (5/2,0) with 0<y<0.3; it is checked that no open place meets these arcs.   usage: near_high_second.py
import itertools as I, math, sys, hashlib
P=range(6);T=[t for t in I.combinations(P,3) if t[0]+t[2]!=2*t[1]];assert len(T)==14
curves=[('c',i,k) for i in P for k in range(1,6)]+[('x',m,0) for m in range(1,10)]
def serves(cu,t):
    if cu[0]=='x': return any(a+b==cu[1] for a,b in I.combinations(t,2))
    return cu[1] in t and any(b-a==cu[2] for a,b in I.combinations(t,2))
def val(cu,x,y2): return x-cu[1]/2 if cu[0]=='x' else (x-cu[1])**2+y2-cu[2]**2
def on(x,y2): return [c for c in curves if abs(val(c,x,y2))<1e-9]
def circ(a,q): return ('g',a,q)       # (x-a)^2+y2=q
def inter(c1,c2):
    def lin(c): return (2,0,c[1]) if c[0]=='x' else (-2*c[1],1,(c[2]**2 if c[0]=='c' else c[2])-c[1]**2)    # in (x,u)
    a,b,r=lin(c1);d,e,s=lin(c2);D=a*e-b*d
    if abs(D)<1e-12: return None
    x=(r*e-s*b)/D;u=(a*s-d*r)/D;return x,u-x*x
def full(S): return len(S)==14
def cov(cs): return {t for t in T for c in cs if serves(c,t)}
specials=set()
for c1,c2 in I.combinations(curves,2):
    z=inter(c1,c2)
    if z and z[1]>1e-9: specials.add((round(z[0],10),round(z[1],10)))
def low(m):
    a=m/2; A0={t for t in T if m and serves(('x',m,0),t)}; w=lambda i:{t for t in T if i in t or (m and any(i+j==m and j in t for j in P))}
    out=[]; fam=[]
    def test(x,y2,gen):   # gen: list of curves c lies on
        base=A0|cov(gen)
        if full(base): return True
        cl=[i for i in P if full(base|w(i))]
        for i,j in I.permutations(cl,2):
            if m and i+j==m: continue
            if m==0: return True
            if (i-a)**2<(j-a)**2 and x is not None and abs((x-a)**2+y2-((i-a)**2+(j-a)**2)/2)<1e-9 and 0<y2 and 4*17.3*math.sqrt(y2)<(j-a)**2-(i-a)**2: return True
        if m==0 and cl and (x is None or abs(x-2.5)<1e-9): return True    # strip: |pc|=|c-j|
        return False
    for x,y2 in specials:
        if test(x,y2,on(x,y2)): out.append((x,math.sqrt(y2)))
    if m==0:
        for c in curves:
            if c==('x',5,0): 
                if test(2.5,None,[c]): fam.append(c)
            elif test(None,None,[c]): fam.append(c)
        if test(None,None,[]): fam.append('free')
    else:
        for i,j in I.permutations(P,2):
            if (i-a)**2<(j-a)**2:
                g=circ(a,((i-a)**2+(j-a)**2)/2)
                base=A0
                if full(base|w(i)) and full(base|w(j)): fam.append(('whole circle',m,i,j))
                for c in curves:
                    z=inter(c,g)
                    if z and z[1]>1e-9 and test(z[0],z[1],on(*z)): out.append((z[0],math.sqrt(z[1])))
        for c in curves:
            if full(A0|cov([c])): fam.append(('full',c))
    o=[]
    for z in out:
        if all(abs(z[0]-q[0])+abs(z[1]-q[1])>1e-7 for q in o): o.append(z)
    return o,fam
def good(v):
    d=sorted((a[0]-b[0])**2+(a[1]-b[1])**2 for a,b in I.combinations(v,2)); return d[0]>1e-9 and all(y-x>1e-8*(1+y) for x,y in zip(d,d[1:]))
def ok(O):
    for sg in I.product((1,-1),repeat=len(O)):
        v=[(x,s*y) for (x,y),s in zip(O,sg)]
        for t in I.combinations(P,5-len(O)):
            if good(v+[(i,0) for i in t]): return False
    return True
if hashlib.sha256(open('vertical.txt','rb').read()).hexdigest()!='28c1a51dc35035b1dda12ee29ab0d51f8814a8cd85ef1f1895f09287581bf786': sys.exit('REFUSED: vertical.txt')
L={m:low(m) for m in range(10)}
for m in L: print('class',m,'points',len(L[m][0]),[(round(x,4),round(y,4)) for x,y in L[m][0]],'families',L[m][1])
memo={}
def mx(S,lim5):
    k=(S,lim5)
    if k in memo: return memo[k]
    C=[z for z in L[S[0]][0] if all(any(abs(z[0]-q[0])+abs(z[1]-q[1])<1e-7 for q in L[m][0]) for m in S)]; best=[0,None]
    def go(R,C):
        if len(R)>best[0]: best[0]=len(R);best[1]=R
        for i,z in enumerate(C):
            if abs(z[0]-2.5)<1e-9 and sum(abs(r[0]-2.5)<1e-9 for r in R)>=lim5: continue
            if not all(ok([r,z]) for r in R) or not all(ok([r,s,z]) for r,s in I.combinations(R,2)): continue
            go(R+[z],C[i+1:])
    go([],C); memo[k]=best; return best
top=(0,)
for l in open('vertical.txt'):
    q=l.split();k=int(q[0]);cl=[int(z) for z in q[1::2]];five=cl.count(5);S=tuple(sorted(set(c for c in cl if c!=5))) or (5,);b=mx(S,3-five);top=max(top,(k+b[0],l.strip(),str(b[1])))
B=[tuple(map(float,l.split())) for k in range(6) for l in open('plane_%d.txt'%k)]; B+=[(5-b,5-a,c,d) for a,b,c,d in B]
def arc(f):          # does an open place meet the arc (x-a)^2+y^2=q, 0<y<0.3 ?
    if f[0]!='whole circle': return True
    a=f[1]/2; q=((f[2]-a)**2+(f[3]-a)**2)/2
    for x0,x1,y0,y1 in B:
        lo=max(0,x0-a,a-x1)**2+y0**2; hi=max(abs(x0-a),abs(x1-a))**2+min(y1,.3)**2
        if y0<.3 and lo<=q+1e-3 and hi>=q-1e-3: return True
    return False
alone=mx((0,),3)[0]; n=[len(L[m][0]) for m in L]; print('largest sum',top,'; beside one far point of class 0 at most',alone)
c=n==[12,5,4,8,5,20,5,8,4,5] and top[0]==7 and alone==4 and len(B)==168 and not any(arc(f) for m in L for f in L[m][1])
print('CLOSED: the same numbers of places as near_high.cpp, at most 7 pairs' if c else 'NOT CLOSED: numbers'); sys.exit(not c)
