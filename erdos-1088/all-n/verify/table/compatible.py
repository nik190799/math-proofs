# compatible.py FILE LIMIT: no point on a special circle: |P| + |P|*lines + isolated; if that is too large, 1 + the largest number of isolated places compatible with one isolated place
import sys,math
from itertools import combinations as Co
L=[l.split() for l in open(sys.argv[1])]; P=list(map(int,L[0][1:])); nl=sum(l[0]=='l' for l in L); nc=sum(l[0]=='c' for l in L); lim=int(sys.argv[2])
Z=[]
for l in L:
    if l[0]=='z': S,Q,D=map(int,l[1:]); u=S/D/2; v=math.sqrt(Q/D-u*u); Z+=[(u,v),(u,-v)]
b=len(P)*(1+nl)+len(Z)
if b<=lim: print("case 1:",b); sys.exit()
T=[t for t in Co(P,4) if len({y-x for x,y in Co(t,2)})==6]
def good(P):
    d=sorted((a[0]-b[0])**2+(a[1]-b[1])**2 for a,b in Co(P,2)); return all(y-x>1e-7 for x,y in zip(d,d[1:]))
mx=0
for x in Z:
    if x[1]<0: continue
    W=[[(p,0) for p in t] for t in T if good([(p,0) for p in t]+[x])]; c=0
    for z in Z:
        if z==x: continue
        for i in range(len(W)):
            if good(W[i]+[x,z]):
                if i: W[i],W[i//2]=W[i//2],W[i]
                break
        else: c+=1
    mx=max(mx,c)
print("case 1:",len(P)*(1+nl)+1+mx,"(isolated",len(Z),"max compatible",mx,")"); sys.exit(0 if len(P)*(1+nl)+1+mx<=lim else 1)
