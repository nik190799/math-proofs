# Every tame 4-set of integers 0=x0<..<=30 belongs to family A or B. The last two columns are deliberately false versions, expected to be nonzero.
import itertools
def tame(x): return len({b-a for a,b in itertools.combinations(x,2)})<6
c=[0]*5
for x in itertools.combinations(range(31),4):
    if x[0]: break
    A=x[1]-x[0]==x[3]-x[2]; B=Bo=False
    for T in itertools.combinations(x,3):
        if 2*T[1]==T[0]+T[2]: B=True; y=(set(x)-set(T)).pop(); Bo|=not(T[0]<y<T[2])
    t=tame(x); c[0]+=1;c[1]+=t;c[2]+=t!=(A or B);c[3]+=t!=A;c[4]+=t!=(A or Bo)
print('census: 4-sets',c[0],'tame',c[1],'mismatch A|B',c[2],'| false version A only:',c[3],'| false version, 4th point outside only:',c[4])
