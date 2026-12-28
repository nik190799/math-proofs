# with_five.py SIZES [A1,A2,B1,B2,C1,C2] [notame]: the encoding of with_four.py with the three forms of 5 points added, and with any ranges of the angles (default 46,72,46,72,48,80).
import sys,math,time; sys.path.insert(0,sys.path[0])
import numpy as np, with_four, itertools
from pysat.solvers import Solver
c=lambda k:(math.cos(math.radians(k)),math.sin(math.radians(k)))
F5={'S5':(np.array([(0,0)]+[c(90*k) for k in range(4)]),),'P5':(np.array([c(72*k) for k in range(5)]),),'P4':(np.array([(0,0)]+[c(72*k) for k in range(4)]),)}
old4,old3=with_four.shapes,with_four.shapes3
def sh5(): return [(k,np.array([0.]),0,(lambda _,P=v[0]:P)) for k,v in F5.items()]
R=[int(x) for x in sys.argv[2].split(',')] if len(sys.argv)>2 and ',' in sys.argv[2] else [46,72,46,72,48,80]
def cfgs(sizes):
    r=[]
    for k,ax in enumerate([(7.19,9.4,1,R[0],R[1]),(7.19,9.4,1,180-R[3],180-R[2]),(9.4,9.4,1,R[4],R[5])]):
        n=sizes[k]; with_four.shapes3=sh5 if n==5 else old3
        prs,o=with_four.configs(n,ax); o2=with_four.prune(o); r.append((prs,o2)); print('cluster',k,n,len(o2),flush=True)
    with_four.shapes3=old3; return r
sizes=tuple(map(int,sys.argv[1])); t=time.time(); cf=cfgs(sizes)
nv,C,_=with_four.build(sizes,tame='notame' not in sys.argv,cfgs=cf); s=Solver('cadical153',bootstrap_with=C); print(sizes,sys.argv[2:],'SAT' if s.solve() else 'UNSAT',round(time.time()-t),flush=True)
