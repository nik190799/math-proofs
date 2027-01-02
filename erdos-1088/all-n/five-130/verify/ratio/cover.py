#!/usr/bin/env python3
"""cover.py results.txt units H : exact check (fractions) that the closed units prove |S|<=129 for every c in (0,968/1000], c!=1/2,1/3.
Special part: |special points of S|+|A| <= CAP on the strip; nonspecial part K: |K|<=goal (units M and F or L), goal 28, |K|<=36 on (0,471/100000] (units S1,S2,S3).
Ends are the decimal numbers of the unit lists; every strip is shortened by 1e-9 at both ends (the programs read the ends as double numbers), except at 0 and at the limits 1/2, 1/3 of a chart.
The units G and W end at (or are) one of the numbers 2/3, 1/4 or the root g=(sqrt(5)-1)/2 of c^2+c-1. ROOT is a rational number with |ROOT-g|<10^-15; it stands for g, and the order of g and of all other ends, which differ from g by more than 10^-11, is the order of ROOT and these ends (checked)."""
import sys
from fractions import Fraction as Fr
E=Fr(1,10**9);TOP=Fr(968,1000);ROOT=Fr(618033988749895,10**15)
def sg(x):return (x*x+x-1>0)-(x*x+x-1<0)   # sign of x-g for x>0
RT={'g':(ROOT,sg),'2/3':(Fr(2,3),lambda x:(3*x>2)-(3*x<2)),'1/4':(Fr(1,4),lambda x:(4*x>1)-(4*x<1))}
def main(res,units,H):
    want=[l.strip() for l in open(units)];done={};bad=0
    for l in open(res):
        w=l.split(' | ')
        if len(w)>1 and w[1]=='closed '+H:done[w[0]]=1
    ch={'Z0':(0,1),'Z1':(1,-1),'Zhp':(Fr(1,2),Fr(1,2)),'Zhm':(Fr(1,2),-Fr(1,2)),'Ztp':(Fr(1,3),Fr(1,3)),'Ztm':(Fr(1,3),-Fr(1,3)),'0':(0,1),'1':(1,-1)}
    def iv(c,a,b,raw=0): # open interval of c proved by the strip [a,b]; the value s=0 (limit of the chart) is not claimed
        a,b=Fr(a),Fr(b);p,q=ch[c]
        if raw:assert q>0;return p+q*a,p+q*b
        a=a+E if a else a;b-=E;assert a<b;x,y=p+q*a,p+q*b;return (min(x,y),max(x,y))
    sp=[];M=[];F=[];S=set()
    for u in done:
        w=u.split()
        if w[0] in'EV':sp.append(iv(w[1],w[2],w[3])+(int(w[4]),))
        elif w[0] in'GW':
            a,b=iv(w[1],w[2],w[3],1);x,g=RT[w[-1]]
            if g(a)<0<g(b):sp.append({'-1':(a+E,x),'1':(x,b-E),'0':(x,x)}[w[-2]]+(int(w[4]),))
        elif w[0]=='M':M.append(iv(*w[1:4])+(int(w[4]),))
        elif w[0] in'FL':F.append(iv(*w[1:4])+(int(w[4]),))
        else:S.add(w[0])
    small=(Fr(0),Fr(471,100000)-E) if S=={'S1','S2','S3'} else None
    P={Fr(0),TOP,Fr(1,2),Fr(1,3)}
    for s in sp+M+F+([small] if small else []):P.update(x for x in s[:2] if 0<=x<=TOP)
    P=sorted(P);assert all(x==ROOT or abs(x-ROOT)>Fr(1,10**11) and sg(x)==(x>ROOT)-(x<ROOT) for x in P)
    lim={Fr(0),Fr(1,2),Fr(1,3)};gaps=[]
    def ok(x,y): # every c in the open interval (x,y), or the point x=y
        inn=lambda s:(s[0]<x and y<s[1] or s[0]==x==y==s[1]) if x==y else s[0]<=x and y<=s[1]
        k=max(min([s[2] for s in T if inn(s)],default=999) for T in(M,F));K=k if k<99 else 36 if small and inn(small) else 999
        cap=min([s[2] for s in sp if inn(s)],default=999);return cap+K<=129
    for i,x in enumerate(P):
        if x not in lim and not ok(x,x):gaps.append((x,x))
        if i+1<len(P) and not ok(x,P[i+1]):gaps.append((x,P[i+1]))
    n=sum(u in done for u in want);by={}
    for u in want:k=u.split()[0][0];a=by.setdefault(k,[0,0]);a[1]+=1;a[0]+=u in done
    print('units closed '+', '.join('%s %d/%d'%(k,*v) for k,v in sorted(by.items())))
    g=[]
    for a,b in gaps:
        if g and g[-1][1]>=a:g[-1][1]=b
        else:g.append([a,b])
    for a,b in g:print('GAP c in [%.9f, %.9f]'%(a,b))
    if n==len(want) and not g:print('CLOSED: %d units, |S|<=129 for all c in (0,0.968], c!=1/2, 1/3'%n);return 0
    print('NOT CLOSED: %d of %d units, %d gaps'%(n,len(want),len(g)));return 1
if __name__=='__main__':sys.exit(main(*sys.argv[1:4]))
