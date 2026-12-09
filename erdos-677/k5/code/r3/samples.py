# p-adic solutions of f(t) = 3 f(s) in the residue classes a ratio-3 collision allows.
import random
f=lambda x:x**5-5*x**3+4*x
def lifts(s,p,k,ok):
    roots=[t for t in range(p**3) if (f(t)-3*f(s))%p**3==0 and ok(t)]
    e=3
    while e<k:
        e2=min(k,e+1); new=[]
        for t in roots:
            for j in range(p):
                tt=t+j*p**e
                if (f(tt)-3*f(s))%p**e2==0: new.append(tt)
        roots=new; e=e2
        if len(roots)>40: roots=random.sample(roots,40)
    return roots
random.seed(1); out={2:[],3:[]}
# p=2: s,t both odd; both 0 mod 4; both 2 mod 4   (a=s-2, b=t-2 in the same class mod 4, never 3 mod 4 vs 1? both odd covers a odd)
for cls in [(1,2),(0,4),(2,4)]:
    n=0
    for s in range(3,400):
        if s%cls[1]!=cls[0] and not (cls==(1,2) and s%2==1): continue
        r=lifts(s,2,70,(lambda t:t%2==1) if cls==(1,2) else (lambda t,c=cls:t%4==c[0]))
        for t in r[:2]:
            out[2].append((t,s)); n+=1
        if n>=14: break
# p=3: s = 0 mod 3, t != 0 mod 3
n=0
for s in [3,6,9,12,15,18,21,27,36,45,54,81,90,99,162,243,300,306,729,1458]:
    r=lifts(s,3,45,lambda t:t%3!=0)
    for t in r[:2]: out[3].append((t,s))
for p in (2,3):
    print(p,len(out[p]))
    print('[' + ','.join(f'{t}/{s}' for t,s in out[p]) + ']')
