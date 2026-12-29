# Lemma 2: all patterns of five points whose fours have two to five colours, and the exact decision which of them are not realised. usage: fives.py OUT
import sys,itertools as I
from core import *
E5=[(i,j) for j in range(5) for i in range(j)]
def norm(c): m={};return tuple(m.setdefault(x,len(m)) for x in c)
def ok(c): return all(2<=len({c[k] for k,(i,j) in enumerate(E5) if d not in(i,j)})<=5 for d in range(5))
PM=[[E5.index(tuple(sorted((v[i],v[j])))) for i,j in E5] for v in I.permutations(range(5))]
can=set()
def go(c,k):
    if len(c)==10:
        if ok(c): can.add(min(norm([c[i] for i in q]) for q in PM))
        return
    for x in range(k+1): go(c+[x],max(k,x+1))
go([],0)
few=sum(max(c)<4 for c in can); print('patterns',len(can),'with at most 4 colours',few)
S=Sing(); out=[]; n=Counter()
for c in sorted(can):
    p=''.join(map(str,c)); r=decide(S,p,FAST); few='few' if max(c)<4 else 'many'
    gone=r['v']=='E' or (r['v']=='Z' and r['nrx']==0); n[few,r['v'] if not gone else 'not realised']+=1
    if not gone: out.append(p+' '+few)
S.kill(); print(dict(n),'left',len(out))
if len(can)!=1150 or len(out)!=866: raise SystemExit('UNEXPECTED NUMBERS')
open(sys.argv[1],'w').write('\n'.join(out)+'\n')
