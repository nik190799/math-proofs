# Test of the two limit arguments in curves.cpp. For a pair of arcs next to points of the line the program searches numerically for points p, q on the two arcs such that neither P+p+q nor P+p+q'
# (q' the mirror image) contains a good five; the ratio of their parameters must be among those that curves.cpp allows. In the same way for two pieces of lines perpendicular to the line, far away from it.
# usage: test_arcs.py K ...       reads curves_input.txt and arcs_K.txt; all coordinates are doubled
import sys,re,math,random,itertools as I
ALL=[[int(x) for x in l.split()[1:]] for l in open('curves_input.txt') if l[0]=='P']; P=None; T=list(I.combinations(range(6),3)); random.seed(5)
PD=None
def rb(d,eps):
    d=sorted(d); return all(b-a>eps for a,b in zip(d,d[1:]))
def compat(dp,dq,e1,e2,eps):          # squared distances
    for t in T:
        b=[(P[i]-P[j])**2 for i,j in I.combinations(t,2)]+[dp[i] for i in t]+[dq[i] for i in t]
        if rb(b,eps) and (rb(b+[e1],eps) or rb(b+[e2],eps)): return False
    return True
def arc(name):
    m=re.match(r'C\(([-\d.]+);([\d.]+)\)([+-])',name)
    if m:
        c,r=2*float(m.group(1)),2*float(m.group(2)); s=1 if m.group(3)=='+' else -1
        return c+s*r,lambda h:(-s*h,2*r*h-h*h),lambda h:[(c+s*r-x)**2+2*s*(x-c)*h for x in P]
    a=2*float(re.match(r'L\(([-\d.]+)\)',name).group(1)); return a,lambda h:(0.,h),lambda h:[(a-x)**2+h for x in P]
def pts(A,B,h,rho):                   # squared distances with the main parts exact
    xa,fa,da=A;xb,fb,db=B;ha,hb=rho*h,h;ua,ya=fa(ha);ub,yb=fb(hb);D=xa-xb;base=D*D+2*D*(ua-ub)+(ua-ub)**2;k=2*math.sqrt(ya*yb)
    return da(ha),db(hb),base+ya+yb-k,base+ya+yb+k
def cands(A,B,h):
    N=400; G=[(i+.37)/N for i in range(N+1)]; out=set()
    F=lambda r:(lambda dp,dq,e1,e2:[a-b for a in dp for b in dq if abs(a-b)<.5]+[e-x for e in(e1,e2) for x in dp+dq+[z*z for z in PD] if abs(e-x)<.5])(*pts(A,B,h,r))
    f0=F(G[0])
    for lo,hi in zip(G,G[1:]):
        f1=F(hi)
        if len(f0)!=len(f1): f0=f1; continue
        for n,(x,y) in enumerate(zip(f0,f1)):
            if x*y<0:
                a,b,fa=lo,hi,x
                for _ in range(45):
                    m=(a+b)/2;v=F(m)
                    if len(v)!=len(f0): break
                    if v[n]*fa>0: a=m
                    else: b=m
                out.add((a+b)/2)
        f0=f1
    return out
seen=set(); npairs=ncand=ncomp=bad=ne=0; h=2e-5; nf=nx=nc=fc=fb=0
for k in sys.argv[1:]:
  P=ALL[int(k)]; PD=sorted({abs(a-b) for a,b in I.combinations(P,2)}); lines=open('arcs_%s.txt'%k).read().splitlines()
  for l in lines:
      m=re.match(r'([CL].*) \| ([CL].*) :(.*)$',l)
      if not m: continue
      if (k,l.split(':x')[0],l.split('| ')[1].split(':x')[0]) in seen: continue
      seen.add((k,l.split(':x')[0],l.split('| ')[1].split(':x')[0]))
      npairs+=1; A,B=arc(m.group(1)),arc(m.group(2)); L=re.findall(r'(1/)?\[([\d.]+),([\d.]+)\]',m.group(3)); ne+=not L
      for ch,(X,Y) in enumerate(((A,B),(B,A))):
          ok=[(float(a),float(b)) for s,a,b in L if (s=='1/')==(ch==1)]
          for r in cands(X,Y,h):
              ncand+=1; dp,dq,e1,e2=pts(X,Y,h,r)
              if compat(dp,dq,e1,e2,h*1e-7):
                  ncomp+=1
                  if not any(a-2e-4<=r<=b+2e-4 for a,b in ok): bad+=1; print('NOT ALLOWED BUT FOUND:',l[:150],ch,r)
  for l in lines:
      m=re.match(r'far L\(([-\d.]+)\)\S* \| L\(([-\d.]+)\)\S* : (\d)',l)
      if not m: continue
      a=2*float(m.group(1)); b=2*float(m.group(2)); allow=int(m.group(3)); nf+=1; nx+=not allow; found=False
      for v in [random.uniform(300,900) for _ in range(6)]:
          dp=[(a-x)**2+v*v for x in P]; W=set()
          for x in P:
              for y in P:
                  z=v*v+(a-x)**2-(b-y)**2
                  if z>0: W.add(math.sqrt(z))
              W.add(2*v+0*x)
          for d in PD:
              z=d*d-(a-b)**2
              if z>=0: W|={v+math.sqrt(z),v-math.sqrt(z)}
          for y in P:
              z=(a-b)**2+v*v-(b-y)**2; W.add(z/(2*v))                  # |pq|=|q-y|
              z=v*v-0.; z=(a-y)**2-(a-b)**2                             # |pq|=|p-y| : w^2-2vw=z
              if v*v+z>0: W.add(v+math.sqrt(v*v+z))
          for w in W:
              if w<=0 or (a==b and abs(w-v)<1e-9): continue
              nc+=1; dq=[(b-x)**2+w*w for x in P]
              if compat(dp,dq,(a-b)**2+(v-w)**2,(a-b)**2+(v+w)**2,1e-7): fc+=1; found=True
      if found and not allow: fb+=1; print('NOT ALLOWED BUT FOUND:',l)
print('pairs of arcs next to the line',npairs,'(excluded',ne,'), candidates',ncand,', allowed',ncomp,', of these not found by curves.cpp',bad)
print('pairs of far pieces',nf,'(excluded',nx,'), candidates',nc,', allowed',fc,', of these pairs excluded by curves.cpp',fb)
if bad or fb or min(npairs,ne,ncomp,nf,nx,fc)==0: sys.exit('NOT CLOSED: tests')
print('CLOSED: tests')
