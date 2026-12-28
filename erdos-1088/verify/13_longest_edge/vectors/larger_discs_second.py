# larger_discs_second.py N [omitted rules]: Lemma 63 with the encoding of unions/third.py (all rules at once, CaDiCaL) and a radius for each disc; shares no code with larger.py.  N = 13: the lemma; 12: control.
import sys,os,math,time,itertools as I
src=open(os.path.dirname(os.path.abspath(__file__))+'/../unions/third.py').read().split('def main(')[0]
def rep(a,b):
    global src; assert src.count(a)==1,a; src=src.replace(a,b)
rep("m = len(prs); eq = {}","m = len(prs); eq = {}; er = [RS[cl[i]]+RS[cl[j]] for i, j in prs]")
rep("<= 4*R+1e-9: eq","<= er[x]+er[y]+1e-9: eq")
rep("min(1, 2*R/math.dist(C[w], C[z]))","min(1, (RS[w]+RS[z])/math.dist(C[w], C[z]))")
exec(src)
h=1/(2*math.sqrt(3)); C=[(0.,0.),(1.,0.),(.5,h),(.5,-h),(.5,0.)]; RS=[.0222,.0222,.0128,.0128,.0111]; far=[1,1,2*h,2*h,.5]
assert all(45*r<f for r,f in zip(RS,far))          # isosceles, cap 5 in each disc
assert all((RS[i]+RS[j])/math.dist(C[i],C[j])<=math.sin(math.radians(17.8)) for i in range(5) for j in range(i))   # Lemma 39
skip=tuple(x for x in sys.argv[2:]); N=int(sys.argv[1]); t0=time.time()
V=[v for v in I.product(range(1,6),range(1,6),range(6),range(6),range(6)) if sum(v)==N and not (max(v)==5 and sum(x>=4 for x in v)>1)]
SY=[(0,1,2,3,4),(1,0,2,3,4),(0,1,3,2,4),(1,0,3,2,4)]; V=sorted({max(tuple(v[i] for i in s) for s in SY) for v in V},key=lambda v:(-max(v),v)); mini=[]; op=[]
for v in V:
    if any(all(v[s[i]]>=u[i] for i in range(5)) for u in mini for s in SY): continue
    if not refuted(C,max(RS),list(v),'cadical153',skip): op.append(v); print('SAT',v,flush=True); break
    w=list(v)
    for i in sorted(range(5),key=lambda i:v[i]):
        while w[i]:
            w[i]-=1
            if not refuted(C,max(RS),w,'cadical153',skip): w[i]+=1; break
    mini.append(tuple(w))
print('N',N,'skip',skip,'vectors',len(V),'minimal',mini,'open',op,'%.0f s'%(time.time()-t0)); print('RESULT','all refuted' if not op else 'SATISFIABLE'); sys.exit(bool(op))
