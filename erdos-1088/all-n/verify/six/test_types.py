# Direct test of types_six.py: every set {0,...,M} with six integers and M<=24 has no good five if and only if it lies in one of the leaves.
import sys,itertools as I
import types_six as E
eqs=set()
for C in E.leaves()[1]:
    v=E.values(C); eqs.add(tuple(e for (a,b),e in E.EQ.items() if v[a]==v[b]))
def free(w,m,k): return not any(len({b-a for a,b in I.combinations(q,2)})==k for q in I.combinations(w,m))
n=nf=bad=0; small=set()
for m in range(5,25):
    for mid in I.combinations(range(1,m),4):
        w=(0,)+mid+(m,); g=[w[i+1]-w[i] for i in range(5)]; n+=1; f=free(w,5,10); nf+=f; bad+=f!=any(all(E.dot(e,g)==0 for e in s) for s in eqs)
        if f and free(w,4,6): small.add(E.prim(g))
print('six-point sets',n,', without a good five',nf,', disagreements',bad,', without a good four, up to scaling',small)
if (n,nf,bad)!=(42504,8436,0) or small!={(1,1,1,1,1)}: sys.exit('NOT CLOSED')
print('CLOSED: no disagreement')
