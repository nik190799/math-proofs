#!/usr/bin/env python3
# check.py UNITS RESULTS KEYS: every unit closed, and the strips cover what the text says
import sys
N=43
U=[l.split() for l in open(sys.argv[1])];R={}
K=dict(l.split() for l in open(sys.argv[3]))
for l in open(sys.argv[2]):
    w=l.split()
    if w[2]==K.get(w[0]): R[w[0]]=w[1]
op=[u[0] for u in U if R.get(u[0])!='closed']
def cov(L,a,b):
    for x,y in sorted(L):
        if x<=a: a=max(a,y)
    return a>=b
sp=[(float(u[2]),float(u[3]),int(u[4])) for u in U if u[1]=='special']
assert cov([(a,b) for a,b,c in sp if c<=96],0,.01) and cov([(a,b) for a,b,c in sp if c<=101],.01,.0361)
for p in ('mid28','far28'): assert cov([(float(u[3]),float(u[4])) for u in U if u[1]=='ns' and u[2]==p],.01,.0361)
assert {'spot','disc1','disc0','mid','far'}<={u[2] for u in U}
print('units %d, closed %d (expected %d)'%(len(U),len(U)-len(op),N))
if op or len(U)!=N: print('OPEN:',*op);sys.exit(1)
print('CLOSED: no set S with more than 129 points for .9639 <= c < 1');sys.exit(0)
