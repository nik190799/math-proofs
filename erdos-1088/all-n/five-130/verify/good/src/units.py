# The units: writes CHARTS (Part A: the corner charts of all cells) and UNITS (Part B: the special sets and the half edges, up to similarity). usage: units.py CHARTS UNITS
# Exact covering of the two ratio planes off all lines (collision lines: two points of A coincide; ratio lines: two distances coincide).
# The region is a cone of integer vectors; it is cut by all lines into convex cells; a cell with rays V0..Vk-1 is the union of the 2k triangles (Vi, Vi+Vi+-1, V0+...+Vk-1).
# Chart: v = V + s((m-V) + r(c-m)), 0<s<=1, 0<r<=1. (s=0: vertex, r=0: edge of the cell.) Output: id, then for each point of A the coefficients of 1, s, sr.
import itertools as I, sys
from math import gcd
from functools import reduce
F={'M':([(0,0,-1),(0,0,0),(0,0,1),(1,0,0),(0,1,0)],[(-1,1,0),(1,1,0),(0,0,1)]),   # (d,e,1); region |d|<=e  (d<->e and x->-x)
   'I':([(0,-1,0),(-1,0,0),(1,0,0),(0,1,0),(0,0,1)],[(0,1,0),(1,1,0),(0,0,1)])}   # (a,b,e); region 0<=a<=b, e>=0  (signs of a,b, a<->b, x->-x)
dot=lambda a,b:sum(x*y for x,y in zip(a,b)); sub=lambda a,b:tuple(x-y for x,y in zip(a,b)); add=lambda a,b:tuple(x+y for x,y in zip(a,b))
def prim(v):
    g=reduce(gcd,v); return tuple(x//g for x in v) if g else v
def nm(v):
    for x in v:
        if x: return prim(v if x>0 else tuple(-y for y in v))
    return None
def split(C,f):
    s=[dot(f,v) for v in C]
    if all(x>=0 for x in s) or all(x<=0 for x in s): return [C]
    P=[];N=[];k=len(C)
    for i in range(k):
        a,b,x,y=C[i],C[(i+1)%k],s[i],s[(i+1)%k]
        if x>=0:P.append(a)
        if x<=0:N.append(a)
        if x*y<0:
            m=prim(tuple(abs(y)*p+abs(x)*q for p,q in zip(a,b)));assert dot(f,m)==0;P.append(m);N.append(m)
    return [P,N]
def lines(f):
    d=[sub(a,b) for a,b in I.combinations(f,2)]; return sorted({nm(x) for x in d}|{nm(g) for a,b in I.combinations(d,2) for g in(sub(a,b),add(a,b)) if any(g)})
charts=open(sys.argv[1],'w');units=open(sys.argv[2],'w');tot=0;half=[]
nogood=lambda P:not any(len({abs(a-b) for a,b in I.combinations(Q,2)}-{0})==6 for Q in I.combinations(P,4))
def cells(f,reg):
    L=lines(f);cs=[reg]
    for l in L: cs=[c for C in cs for c in split(C,l)]
    return L,cs
# Part A
for fam,(f,reg) in F.items():
    L,cs=cells(f,reg);n=0
    for a,b in zip(reg,reg[1:]+reg[:1]):      # the walls of the cone are planes of the arrangement
        w=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]);assert nm(w) in L
    for q,C in enumerate(cs):
        k=len(C);c=reduce(add,C);assert all(dot(l,c)!=0 for l in L) and not nogood([dot(p,c) for p in f])      # c: an interior point of the cell; A has a good four there
        for i in range(k):
            for j in(1,-1):
                V=C[i];m=add(V,C[(i+j)%k]);n+=1
                charts.write('%s%d.%d%s '%(fam,q,i,'+' if j>0 else '-')+' '.join('%d %d %d'%(dot(p,V),dot(p,sub(m,V)),dot(p,sub(c,m))) for p in f)+'\n')
    tot+=n;print(fam+':',len(L),'planes',len(cs),'cells',n,'charts')
# Part B
def srt(V,m):   # canonical name of the pair of 5-vectors
    best=None
    for sg in(1,-1):
        z=sorted((sg*(a*1000003+b*1234577),sg*a,sg*b) for a,b in zip(V,m)); A=[x[1]-z[0][1] for x in z];B=[x[2]-z[0][2] for x in z]
        g=reduce(gcd,A) or 1;h=reduce(gcd,B) or 1;k=(tuple(x//g for x in A),tuple(x//h for x in B))
        if best is None or k<best:best=k
    return best
se={};sv={}
ne=nv=0;co=0;ng=set();nge=0
for fam,(f,reg) in F.items():
    L,cs=cells(f,reg)
    for q,C in enumerate(cs):
        k=len(C)
        for i in range(k):
            V=C[i];a=[dot(p,V) for p in f]
            if len(set(a))==5:
                z=sorted(a);z=[x-z[0] for x in z];g=reduce(gcd,z);z=tuple(x//g for x in z);z=min(z,tuple(z[-1]-x for x in reversed(z)))
                if nogood(z): ng.add(z)
                else: sv[z]=1
            else: co+=1
            for j in(1,-1):
                m=add(V,C[(i+j)%k]);b=[dot(p,m) for p in f]
                if len(set(b))<5: continue            # a collision line: excluded
                K=srt(a,b)
                if K in se: continue
                se[K]=1;gen=[x*1000003+(y-x)*617 for x,y in zip(a,b)]
                if nogood(gen):
                    for y in(a,b): z=sorted(y);assert z[0]+z[4]==z[1]+z[3]==2*z[2]      # {0,+-c,+-1}: not treated in this part
                    nge+=1;continue
                half.append('%s%d.%d%s '%(fam,q,i,'+' if j>0 else '-')+' '.join('%d %d 0'%(x,y-x) for x,y in zip(a,b))+'\n');ne+=1
for z in sorted(sv,key=lambda z:(z[-1],z)): units.write('S'+'_'.join(map(str,z))+' '+' '.join('%d 0 0'%x for x in z)+'\n')
units.writelines(half);charts.close();units.close()
print('half edges with a good four:',ne,' without:',nge,'  special sets with a good four:',len(sv),' without:',' '.join(''.join(map(str,z)) for z in sorted(ng)))
sys.exit(0 if (tot,ne,len(sv))==(666,164,4) else 1)
