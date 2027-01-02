# solve_test.py SOLVE WORK N: small random instances (every element belongs to one group, a forbidden set has at most one element of each group, as in the last step), the answer of solve.cpp against a complete search
import sys,random,subprocess
from itertools import product
S,W,N=sys.argv[1],sys.argv[2],int(sys.argv[3]);random.seed(4);bad=0
for it in range(N):
    G=random.randint(2,6);ne=3*G;O=[(g,random.randint(1,6),random.sample(range(3*g,3*g+3),random.randint(1,3))) for g in range(G) for _ in range(random.randint(1,4))]
    Fb=[[3*g+random.randrange(3) for g in random.sample(range(G),random.randint(2,min(G,4)))] for _ in range(random.randint(2,14))];by=[[None]+[o for o in O if o[0]==g] for g in range(G)];best=0
    for c in product(*by):
        e={x for o in c if o for x in o[2]}
        if not any(set(f)<=e for f in Fb):best=max(best,sum(o[1] for o in c if o))
    open(W+'/s.opt','w').write(''.join(f"O {g} {w} {len(e)} {' '.join(map(str,e))}\n" for g,w,e in O)+''.join(f"F {len(f)} {' '.join(map(str,f))}\n" for f in Fb))
    for goal in (best,best+1):
        r='not reachable' in subprocess.run([S,W+'/s.opt',str(goal)],capture_output=True,text=True).stdout
        if r!=(goal>best):bad+=1;print('WRONG',it,goal,best,r)
print('solve:',N,'instances,',bad,'wrong');sys.exit(bad>0)
