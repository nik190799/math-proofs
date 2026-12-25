# own check of tame 4-,5-,6-,7-sets on a line (gaps, all difference coincidences) by exact subspace branching
import itertools, sys
from fractions import Fraction as Fr
from sympy import Matrix, Rational
import sympy
def eqs4(idx,n): # points idx (4 of n), gaps n-1; vectors of differences
    d=[]
    for i,j in itertools.combinations(idx,2): d.append([1 if i<=k<j else 0 for k in range(n-1)])
    o=set()
    for a,b in itertools.combinations(d,2):
        v=tuple(x-y for x,y in zip(a,b))
        if any(x>0 for x in v) and any(x<0 for x in v): o.add(v)
    return list(o)
from scipy.optimize import linprog
import numpy as np
def positive(N): # exists c with N c >=1 (rows gaps)
    A=np.array(N,dtype=float); r=linprog(np.zeros(A.shape[1]),A_ub=-A,b_ub=-np.ones(A.shape[0]),bounds=[(None,None)]*A.shape[1]); return r.status==0
def run(n):
    quad=[eqs4(q,n) for q in itertools.combinations(range(n),4)]
    res=set(); seen=set()
    def rec(M,qi):
        N=M.nullspace() if M.rows else [sympy.eye(n-1)[:,i] for i in range(n-1)]
        if not N: return
        B=Matrix.hstack(*N)
        if not positive([[float(x) for x in B[i,:]] for i in range(n-1)]): return
        key=tuple(M.rref()[0]) if M.rows else ()
        if (key,qi) in seen: return
        seen.add((key,qi))
        while qi<len(quad):
            if any(all(x==0 for x in Matrix([list(e)])*B) for e in quad[qi]): qi+=1
            else: break
        if qi==len(quad): res.add(tuple(map(tuple,B.T.rref()[0].tolist()))); return
        for e in quad[qi]:
            R=Matrix(M.tolist()+[list(e)]).rref()[0]; rows=[R[i,:] for i in range(R.rows) if any(R[i,:])]; rec(Matrix.vstack(*rows),qi+1)
    rec(Matrix(0,n-1,[]),0); return res
for n in (4,5,6,7):
    r=run(n); print(n,len(r)); 
    for x in sorted(r,key=str): 
        if n<=6: print('  ',x)
